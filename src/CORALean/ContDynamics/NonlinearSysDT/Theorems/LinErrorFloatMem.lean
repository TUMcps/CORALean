module

public import CORALean.ContDynamics.NonlinearSysDT.Operations.LinErrorFloat
public import CORALean.ContSet.Conversion.Float.Theorems.IntervalZonotopeContains
public import CORALean.ContSet.Conversion.Float.Theorems.ZonotopeIntervalContains
public import CORALean.ContSet.Interval.Float.Theorems.AppendToSet
public import CORALean.ContSet.Interval.Float.Theorems.Basic
public import CORALean.ContSet.Interval.Float.Theorems.CubicBoxOuter
public import CORALean.ContSet.Interval.Float.Theorems.MatPlusOuter
public import CORALean.ContSet.Interval.Float.Theorems.MemPoint
public import CORALean.ContSet.Interval.Float.Theorems.MtimesIntervalMatOuter
public import CORALean.ContSet.Interval.Float.Theorems.PlusOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.Basic
public import CORALean.ContSet.Zonotope.Float.Theorems.CartProdExact
public import CORALean.ContSet.Zonotope.Float.Theorems.CompactZerosExact
public import CORALean.ContSet.Zonotope.Float.Theorems.PlusOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.QuadMapTriFilteredOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.ReduceGirardOuter

@[expose] public section

/-!
# The float abstraction error of a discrete step holds the remainder

Taylor's theorem expands the field about the point with a Hessian from the boxes of the step, or one
at the point and a cubic remainder from the boxes of the third derivatives. The quadratic form of a
matrix near the stored center is that of the center, which `quadMapTriFiltered` maps, and a rest of
at most `½ |dz|ᵀ rad |dz|`; `cubicBox` holds the cubic remainder.

## Inputs
* `fm` – float model with third derivatives
* `sys` – the system
* `κ` – tensor order
* `oe` – order the deviations are reduced to for the quadratic map
* `ρ` – order of the result
* `A` – center of the state Jacobian
* `B` – center of the input Jacobian
* `xs` – state expansion point
* `us` – input expansion point
* `Zx` – the states' deviations from the point
* `Zu` – the inputs' deviations from the point
* `E` – the error
* `x` – a state
* `u` – an input near the point

## Hypotheses
* `h` – the model encloses the system
* `hE` – the error was found
* `hx` – the state's deviation lies in its set
* `hu` – the input's deviation lies in its set

## Conclusion
* the remainder of the linearization lies in the error
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic Matrix ContSet ContSetLike

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A box joined with the origin holds the box and the origin. -/
private theorem aux_withOrigin {k : ℕ} (I : Interval (Vec 𝕋 k)) : -- --- CONCL ---
    I.toSet ⊆ (NonlinearSysDT.step_withOrigin I).toSet
      ∧ (0 : Vec ℝ k) ∈ (NonlinearSysDT.step_withOrigin I).toSet := by -- --- PROOF ---
  refine ⟨fun y hy i => ?_, fun i => ?_⟩
  · show toReal (minimum (I.inf i) zero) ≤ y i ∧ y i ≤ toReal (maximum (I.sup i) zero)
    rw [toReal_minimum, toReal_maximum]
    exact ⟨min_le_of_left_le (hy i).1, le_max_of_le_left (hy i).2⟩
  · show toReal (minimum (I.inf i) zero) ≤ 0 ∧ 0 ≤ toReal (maximum (I.sup i) zero)
    rw [toReal_minimum, toReal_maximum, toReal_zero]
    exact ⟨min_le_right _ _, le_max_right _ _⟩

/-- A member of a box is at most its magnitude, entry by entry. -/
private theorem aux_abs_le {k : ℕ} {I : Interval (Vec 𝕋 k)} {y : Vec ℝ k} (hy : y ∈ I.toSet)
    (i : Fin k) : |y i| ≤ toReal (I.normMag i) := by
  rw [Interval.normMag, toReal_maximum, toReal_absolute, toReal_absolute]
  exact abs_le_max_abs_abs (hy i).1 (hy i).2

/-- An entry of a matrix of a box is within `step_radMat` of the stored center. -/
private theorem aux_radMat {k : ℕ} {H : Interval (Mat 𝕋 k k)} {M : Mat ℝ k k} (hM : M ∈ H.toSet)
    (a b : Fin k) : -- --- CONCL ---
    |M a b - toReal (H.centerMat a b)|
      ≤ toReal (NonlinearSysDT.step_radMat H a b) := by -- --- PROOF ---
  have h1 : toReal (H.inf a b) ≤ M a b := (hM (a, b)).1
  have h2 : M a b ≤ toReal (H.sup a b) := (hM (a, b)).2
  unfold NonlinearSysDT.step_radMat Interval.centerMat
  -- the four roundings
  have e1 := add_le_addUp (half (subUp (H.sup a b) (H.inf a b)))
    (subUp (half (addUp (H.inf a b) (H.sup a b))) (half (addDown (H.inf a b) (H.sup a b))))
  have e2 := sub_le_subUp (H.sup a b) (H.inf a b)
  have e3 := sub_le_subUp (half (addUp (H.inf a b) (H.sup a b)))
    (half (addDown (H.inf a b) (H.sup a b)))
  have e4 := add_le_addUp (H.inf a b) (H.sup a b)
  have e5 := addDown_le_add (H.inf a b) (H.sup a b)
  rw [toReal_half] at e1 e3 ⊢
  rw [toReal_half] at e3
  rw [abs_le]
  constructor <;> linarith

/-- An entry of a vector built from a function. -/
private theorem aux_get_ofFn {α : Type} {k : ℕ} (g : Fin k → α) (i : Fin k) :
    (Vector.ofFn g).get i = g i := by
  show (Vector.ofFn g)[i.val] = g i
  simp

/-- The quadratic form of matrices from the boxes: a point of the mapped set and a bounded rest. -/
private theorem aux_quadratic {H : Fin n → Interval (Mat 𝕋 (n + m) (n + m))}
    {M : Fin n → Mat ℝ (n + m) (n + m)} (hM : ∀ i, M i ∈ (H i).toSet)
    {Z : Zonotope (Vec 𝕋 (n + m))} {dz : Vec ℝ (n + m)} (hz : dz ∈ Z.toSet) {a : Vec 𝕋 (n + m)}
    (ha : ∀ i, |dz i| ≤ toReal (a i)) : -- --- CONCL ---
    ∃ q ∈ (NonlinearSysDT.step_quadratic H Z a).1.toSet,
      ∃ r ∈ (⟨-(NonlinearSysDT.step_quadratic H Z a).2, (NonlinearSysDT.step_quadratic H Z a).2⟩ :
        Interval (Vec 𝕋 n)).toSet,
        (fun i => dz ⬝ᵥ (M i *ᵥ dz) / 2) = q + r := by -- --- PROOF ---
  simp only [NonlinearSysDT.step_quadratic, aux_get_ofFn, Interval.materialiseMat_eq]
  set c : Fin n → Mat ℝ (n + m) (n + m) := fun i => Scalar.toRealMat (H i).centerMat with hc
  -- the map's guarantee at the point, its matrices halved exactly
  have hq := Zonotope.quadMapTriFiltered_outer (fun i a b => half ((H i).centerMat a b)) _
    (Set.mem_image_of_mem _ hz)
  refine ⟨_, hq, fun i => dz ⬝ᵥ ((M i - c i) *ᵥ dz) / 2, fun i => ?_, ?_⟩
  · -- the rest, bounded by the radii
    have hb := abs_bilin_le_bilinUp (a := a) (b := a) (P := NonlinearSysDT.step_radMat (H i))
      (M := M i - c i) ha ha fun j k => aux_radMat (hM i) j k
    show toReal (neg ((Vector.ofFn _).get i)) ≤ dz ⬝ᵥ ((M i - c i) *ᵥ dz) / 2
      ∧ dz ⬝ᵥ ((M i - c i) *ᵥ dz) / 2 ≤ toReal ((Vector.ofFn _).get i)
    rw [toReal_neg, aux_get_ofFn, toReal_half]
    obtain ⟨h1, h2⟩ := abs_le.mp hb
    constructor <;> linarith
  · funext i
    have hhalf : (toRealMat fun a b => half ((H i).centerMat a b)) = (1 / 2 : ℝ) • c i := by
      funext a b
      change toReal (half ((H i).centerMat a b)) = 1 / 2 * toReal ((H i).centerMat a b)
      rw [toReal_half]
      ring
    simp only [Pi.add_apply, Real.PolyZonotope.quadEval]
    rw [hhalf, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sub_mulVec, dotProduct_sub]
    ring

/-- A sum of members lies in the sum of the zonotopes. -/
private theorem aux_add_mem {Z₁ Z₂ : Zonotope (Vec 𝕋 n)} {x y : Vec ℝ n} (hx : x ∈ Z₁.toSet)
    (hy : y ∈ Z₂.toSet) : x + y ∈ (Z₁ ⊞ Z₂).toSet :=
  Plus.plus_outer (S := Zonotope (Vec 𝕋 n)) _ _ (Set.add_mem_add hx hy)

/-- What the centers `A`, `B` leave of the Jacobians lies in its box. -/
private theorem aux_slack {Bx : Interval (Mat 𝕋 n n)} {Bu : Interval (Mat 𝕋 n m)}
    {Jx : Mat ℝ n n} {Ju : Mat ℝ n m} (hJx : Jx ∈ Bx.toSet) (hJu : Ju ∈ Bu.toSet) (A : Mat 𝕋 n n)
    (B : Mat 𝕋 n m) {Ix : Interval (Vec 𝕋 n)} {Iu : Interval (Vec 𝕋 m)} {dx : Vec ℝ n}
    {du : Vec ℝ m} (hx : dx ∈ Ix.toSet) (hu : du ∈ Iu.toSet) : -- --- CONCL ---
    (Jx - Scalar.toRealMat A) *ᵥ dx + (Ju - Scalar.toRealMat B) *ᵥ du
      ∈ (NonlinearSysDT.step_slack Bx Bu A B Ix Iu).toSet := by -- --- PROOF ---
  have hneg : ∀ {k l : ℕ} (C : Mat 𝕋 k l), -Scalar.toRealMat C ∈
      (Interval.point (α := Mat 𝕋 k l) (-C)).toSet := by
    rintro k l C ⟨i, j⟩
    have e : toReal (neg (C i j)) = -toReal (C i j) := toReal_neg _
    exact ⟨e.le, e.ge⟩
  refine Interval.plus_outer _ _ (Set.add_mem_add ?_ ?_)
  · exact Interval.mtimesIntervalMat_outer _ _ (Set.mem_iUnion₂.mpr
      ⟨_, sub_eq_add_neg Jx _ ▸ Interval.matPlus_outer _ _ hJx (hneg A), _, hx, rfl⟩)
  · exact Interval.mtimesIntervalMat_outer _ _ (Set.mem_iUnion₂.mpr
      ⟨_, sub_eq_add_neg Ju _ ▸ Interval.matPlus_outer _ _ hJu (hneg B), _, hu, rfl⟩)


-- =======================================  MAIN THEOREM  ======================================= --

theorem NonlinearSysDT.linErrorFloat_mem {fm : NonlinearSys.FloatThirdModel 𝕋 n m}
    {sys : NonlinearSys n m} (h : fm.Encloses sys) {κ oe ρ : ℕ} {A : Mat 𝕋 n n} {B : Mat 𝕋 n m}
    {xs : Vec 𝕋 n} {us : Vec 𝕋 m} {Zx : Zonotope (Vec 𝕋 n)} {Zu : Zonotope (Vec 𝕋 m)}
    {E : Zonotope (Vec 𝕋 n)} (hE : E ∈ NonlinearSysDT.linErrorFloat fm κ oe ρ A B xs us Zx Zu)
    {x : Vec ℝ n} {u : Vec ℝ m} (hx : x - toRealVec xs ∈ Zx.toSet)
    (hu : u - toRealVec us ∈ Zu.toSet) : -- --- CONCL ---
    sys.f x u - (sys.f (toRealVec xs) (toRealVec us) + Scalar.toRealMat A *ᵥ (x - toRealVec xs)
      + Scalar.toRealMat B *ᵥ (u - toRealVec us)) ∈ E.toSet := by -- --- PROOF ---
  simp only [NonlinearSysDT.linErrorFloat, Interval.materialise_eq, Zonotope.materialise_eq] at hE
  set IHx := NonlinearSysDT.step_withOrigin Zx.interval with hIx
  set IHu := NonlinearSysDT.step_withOrigin Zu.interval with hIu
  set X := Interval.plus IHx (Interval.point xs) with hX
  set U := Interval.plus IHu (Interval.point us) with hU
  set dx := x - toRealVec xs with hdx
  set du := u - toRealVec us with hdu
  set dz := Fin.append dx du with hdz
  -- 1. the deviations in their boxes and in the set the Hessians map
  have hxI : dx ∈ IHx.toSet := (aux_withOrigin _).1 (Zonotope.interval_contains Zx hx)
  have huI : du ∈ IHu.toSet := (aux_withOrigin _).1 (Zonotope.interval_contains Zu hu)
  have hz : dz ∈ ((Zx.reduceGirard oe).cartProd Zu).toSet := by
    rw [Zonotope.cartProd_exact]
    exact ⟨(dx, du), ⟨Zonotope.reduceGirard_outer _ _ hx, hu⟩, rfl⟩
  have hzI : dz ∈ (Interval.append IHx IHu).toSet := by
    rw [Interval.append_toSet]
    exact ⟨(dx, du), ⟨hxI, huI⟩, rfl⟩
  have ha : ∀ i, |dz i| ≤ toReal (Fin.append IHx.normMag IHu.normMag i) := fun i => by
    induction i using Fin.addCases with
    | left i => rw [hdz, Fin.append_left, Fin.append_left]; exact aux_abs_le hxI i
    | right i => rw [hdz, Fin.append_right, Fin.append_right]; exact aux_abs_le huI i
  -- 2. the point and the pair `(x, u)` in the boxes around the point
  have hp : toRealVec xs ∈ (Interval.point xs).toSet := Interval.mem_point (α := Vec 𝕋 n) xs
  have hq : toRealVec us ∈ (Interval.point us).toSet := Interval.mem_point (α := Vec 𝕋 m) us
  have hxX : x ∈ X.toSet := by
    have := Interval.plus_outer IHx (Interval.point xs) (Set.add_mem_add hxI hp)
    rwa [hdx, sub_add_cancel] at this
  have huU : u ∈ U.toSet := by
    have := Interval.plus_outer IHu (Interval.point us) (Set.add_mem_add huI hq)
    rwa [hdu, sub_add_cancel] at this
  have hsX : toRealVec xs ∈ X.toSet := by
    have := Interval.plus_outer IHx (Interval.point xs) (Set.add_mem_add (aux_withOrigin _).2 hp)
    rwa [zero_add] at this
  have hsU : toRealVec us ∈ U.toSet := by
    have := Interval.plus_outer IHu (Interval.point us) (Set.add_mem_add (aux_withOrigin _).2 hq)
    rwa [zero_add] at this
  split_ifs at hE with hD hκ hD'
  · -- 3. the third order
    obtain ⟨T, hT, rfl⟩ := Option.map_eq_some_iff.mp hE
    obtain ⟨Jx, hJx, Ju, hJu, H, hH, C, hC, htay⟩ :=
      h.third_mem X U xs us T hT hD hsX hsU x hxX u huU
    rw [← hdx, ← hdu, ← hdz] at htay
    obtain ⟨q, hq', r, hr, hqr⟩ := aux_quadratic hH hz ha
    have hs := aux_slack hJx hJu A B hxI huI
    have hb := Interval.zonotope_contains _ (Interval.plus_outer _ _ (Set.add_mem_add
      (Interval.cubicBox_outer hC hzI) (Interval.plus_outer _ _ (Set.add_mem_add hs hr))))
    rw [← Zonotope.compactZeros_exact] at hb
    convert Zonotope.reduceGirard_outer _ ρ (aux_add_mem hq' hb) using 1
    have hf := eq_add_of_sub_eq htay
    funext i
    have hqi := congrFun hqr i
    simp only [Pi.add_apply] at hqi
    simp only [hf, Pi.add_apply, Pi.sub_apply, Matrix.sub_mulVec]
    linarith
  · -- 4. the second order
    obtain rfl := Option.some.inj hE
    obtain ⟨Jx, hJx, Ju, hJu, H, hH, htay⟩ :=
      h.taylor_mem X U xs us hD' hD hsX hsU x hxX u huU
    rw [← hdx, ← hdu, ← hdz] at htay
    obtain ⟨q, hq', r, hr, hqr⟩ := aux_quadratic hH hz ha
    have hb := Interval.zonotope_contains _ (Interval.plus_outer _ _
      (Set.add_mem_add (aux_slack hJx hJu A B hxI huI) hr))
    rw [← Zonotope.compactZeros_exact] at hb
    convert Zonotope.reduceGirard_outer _ ρ (aux_add_mem hq' hb) using 1
    have hf := eq_add_of_sub_eq htay
    funext i
    have hqi := congrFun hqr i
    simp only [Pi.add_apply] at hqi
    simp only [hf, Pi.add_apply, Pi.sub_apply, Matrix.sub_mulVec]
    linarith
  all_goals simp at hE

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
