module

public import Batteries.Data.Vector.Lemmas
public import CORALean.ContDynamics.NonlinParamSys.Operations.ParamStepFloat
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprExistsEvalEqTaylor
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprIsRegularCheckSound
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynModelFloatDerivMem
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynModelFloatDom
public import CORALean.ContSet.Conversion.Float.Theorems.ZonotopeIntervalContains
public import CORALean.ContSet.Interval.Float.Theorems.Basic
public import CORALean.ContSet.Interval.Float.Theorems.MemPoint
public import CORALean.ContSet.Interval.Float.Theorems.PlusOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.RecenterSubMem
public import CORALean.Global.Float.SumLeFoldlAddUp

@[expose] public section

/-!
# The remainder of the linearization at any parameter lies in the box of `step_remainder`

At a fixed parameter `p` the field is expanded about `(x✱, u✱, p)`, so the parameters add nothing
to the second-order term `½ dzᵀ H dz`, `dz = (x - x✱, u - u✱, 0)`.

## Inputs
* `prec` – precision of the elementary functions
* `f` – expression trees of the field
* `xs` – expansion point
* `U` – set of the inputs
* `P` – box of the parameters
* `Z` – box of the states relative to the point

## Hypotheses
* none

## Conclusion
* a box the model holds on has the states, the inputs and the parameters, the bound is not negative,
  and the distance of the field to its linearization at the same parameter is within it
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m q : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

omit [ToRat 𝕋] in
/-- A member of a box is within its magnitudes. -/
private theorem aux_normMag {d : ℕ} {I : Interval (Vec 𝕋 d)} {y : Vec ℝ d} (hy : y ∈ I.toSet)
    (i : Fin d) : |y i| ≤ toReal (I.normMag i) := by
  have h1 : toReal (I.inf i) ≤ y i := (hy i).1
  have h2 : y i ≤ toReal (I.sup i) := (hy i).2
  rw [Interval.normMag, toReal_maximum, toReal_absolute, toReal_absolute]
  exact abs_le_max_abs_abs h1 h2

omit [ToRat 𝕋] in
/-- The bound of the quadratic form. -/
private theorem aux_quadratic {d : ℕ} {dz : Vec 𝕋 d} {H : Mat 𝕋 d d} {z : Vec ℝ d}
    {M : Mat ℝ d d} (hz : ∀ j, |z j| ≤ toReal (dz j))
    (hM : ∀ j l, |M j l| ≤ toReal (H j l)) : -- --- CONCL ---
    |∑ j, (∑ l, M j l * z l) * z j| ≤ toReal (NonlinParamSys.step_quadraticUp dz H)
      := by -- --- PROOF ---
  have hin : ∀ l, ∑ j, |z j| * |M j l| ≤ toReal ((List.finRange d).foldl
      (fun s j => addUp s (mulUp (dz j) (H j l))) zero) := fun l =>
    sum_le_foldl_addUp dz (fun j => H j l) fun j =>
      mul_le_mul (hz j) (hM j l) (abs_nonneg _) ((abs_nonneg _).trans (hz j))
  calc |∑ j, (∑ l, M j l * z l) * z j|
      = |∑ l, ∑ j, z j * M j l * z l| := by
        rw [Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun l _ => by ring
    _ ≤ ∑ l, (∑ j, |z j| * |M j l|) * |z l| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_mul]
    _ ≤ _ := sum_le_foldl_addUp _ dz fun l => mul_le_mul (hin l) (hz l) (abs_nonneg _)
        ((Finset.sum_nonneg fun j _ => by positivity).trans (hin l))


-- =======================================  MAIN THEOREM  ======================================= --

theorem NonlinParamSys.paramStepFloat_remainder {prec : ℕ} {f : Fin n → DynExpr 𝕋} {xs : Vec 𝕋 n}
    {U : Zonotope (Vec 𝕋 m)} {P : Interval (Vec 𝕋 q)} {Z : Interval (Vec 𝕋 n)} : -- --- CONCL ---
    ∀ l ∈ NonlinParamSys.step_remainder (NonlinearSys.dynModelFloat prec n (m + q) f) xs U P Z,
      (∃ X V, (NonlinearSys.dynModelFloat prec n (m + q) f).dom X V = true ∧
        (∀ x : Vec ℝ n, x - toRealVec xs ∈ Z.toSet → x ∈ X.toSet) ∧
        ∀ u ∈ U.toSet, ∀ p ∈ P.toSet, (Fin.append u p : Vec ℝ (m + q)) ∈ V.toSet) ∧
      (∀ i, 0 ≤ toReal (l i)) ∧
      ∀ x : Vec ℝ n, x - toRealVec xs ∈ Z.toSet → ∀ u ∈ U.toSet, ∀ p ∈ P.toSet, ∀ i,
        |(f i).eval x (Fin.append u p)
          - ((f i).eval (toRealVec xs) (Fin.append (toRealVec U.c) p)
            + ∑ j : Fin n, ((f i).diff n j).eval (toRealVec xs) (Fin.append (toRealVec U.c) p)
              * (x j - toReal (xs j))
            + ∑ j : Fin m, ((f i).diff n (n + (j : ℕ))).eval (toRealVec xs)
              (Fin.append (toRealVec U.c) p) * (u j - toReal (U.c j)))|
          ≤ toReal (l i) := by -- --- PROOF ---
  intro l hl
  unfold NonlinParamSys.step_remainder at hl
  dsimp only at hl
  split_ifs at hl with hdom
  swap
  · cases hl
  rw [Option.mem_some_iff] at hl
  subst hl
  simp only [Interval.materialise_eq, Vector.get_ofFn] at hdom ⊢
  set Z₀ : Interval (Vec 𝕋 n) :=
    ⟨fun i => minimum (Z.inf i) zero, fun i => maximum (Z.sup i) zero⟩ with hZ₀
  set X := Interval.plus Z₀ (Interval.point xs) with hX
  set V := Interval.append (⟨fun i => minimum (U.interval.inf i) (U.c i),
    fun i => maximum (U.interval.sup i) (U.c i)⟩ : Interval (Vec 𝕋 m)) P with hV
  -- 1. the boxes hold the points, and those of the expansion
  have hZ0 : ∀ y ∈ Z.toSet, y ∈ Z₀.toSet := fun y hy i => by
    show toReal (minimum (Z.inf i) zero) ≤ y i ∧ y i ≤ toReal (maximum (Z.sup i) zero)
    rw [toReal_minimum, toReal_maximum]
    exact ⟨min_le_of_left_le (hy i).1, le_max_of_le_left (hy i).2⟩
  have hZz : (0 : Vec ℝ n) ∈ Z₀.toSet := fun i => by
    show toReal (minimum (Z.inf i) zero) ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ toReal (maximum (Z.sup i) zero)
    rw [toReal_minimum, toReal_maximum, toReal_zero]
    exact ⟨min_le_right _ _, le_max_right _ _⟩
  have hXm : ∀ y ∈ Z₀.toSet, y + toRealVec xs ∈ X.toSet := fun y hy =>
    Interval.plus_outer _ _ (Set.add_mem_add hy (Interval.mem_point (α := Vec 𝕋 n) xs))
  have hx₀ : toRealVec xs ∈ X.toSet := by
    have h := hXm 0 hZz
    rwa [zero_add] at h
  -- inputs and parameters, and the expansion point's input
  have hVm : ∀ u : Vec ℝ m, (u ∈ U.toSet ∨ u = toRealVec U.c) → ∀ p ∈ P.toSet,
      (Fin.append u p : Vec ℝ (m + q)) ∈ V.toSet := by
    intro u hu p hp i
    show toReal (Fin.append _ P.inf i) ≤ Fin.append u p i
      ∧ Fin.append u p i ≤ toReal (Fin.append _ P.sup i)
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left, toReal_minimum, toReal_maximum]
      rcases hu with hu | hu
      · have h := Zonotope.interval_contains U hu i
        exact ⟨min_le_of_left_le h.1, le_max_of_le_left h.2⟩
      · rw [hu]
        exact ⟨min_le_right _ _, le_max_right _ _⟩
    · simp only [Fin.append_right]; exact hp i
  have hxm : ∀ x : Vec ℝ n, x - toRealVec xs ∈ Z.toSet → x ∈ X.toSet := fun x hx => by
    have h := hXm _ (hZ0 _ hx)
    rwa [sub_add_cancel] at h
  refine ⟨⟨X, V, hdom, hxm, fun u hu p hp => hVm u (Or.inl hu) p hp⟩, fun i => ?_, ?_⟩
  · -- the bound of the zero form
    have hmag : ∀ {d : ℕ} (I : Interval (Vec 𝕋 d)) j, 0 ≤ toReal (I.normMag j) := fun I j => by
      rw [Interval.normMag, toReal_maximum, toReal_absolute]
      exact le_max_of_le_left (abs_nonneg _)
    -- all bounds are magnitudes
    have h := aux_quadratic (z := (0 : Vec ℝ (n + (m + q)))) (M := 0)
      (dz := Fin.append Z₀.normMag (Fin.append (Recenter.recenter U).interval.normMag
        fun _ => zero)) (H := fun j l => maximum
        (absolute (((NonlinearSys.dynModelFloat prec n (m + q) f).hess X V i).inf j l))
        (absolute (((NonlinearSys.dynModelFloat prec n (m + q) f).hess X V i).sup j l)))
      (fun j => by
        rw [Pi.zero_apply, abs_zero]
        refine Fin.addCases (fun j => ?_) (fun j => Fin.addCases (fun j => ?_) (fun k => ?_) j) j
        · rw [Fin.append_left]; exact hmag _ j
        · rw [Fin.append_right, Fin.append_left]; exact hmag _ j
        · rw [Fin.append_right, Fin.append_right, toReal_zero])
      (fun j l => by
        rw [Matrix.zero_apply, abs_zero, toReal_maximum, toReal_absolute]
        exact le_max_of_le_left (abs_nonneg _))
    show 0 ≤ toReal (half _)
    rw [toReal_half]
    exact div_nonneg ((abs_nonneg _).trans h) zero_le_two
  intro x hx u hu p hp i
  -- 2. the expansion of the tree on the segment
  have hsegx := fun s hs =>
    (Interval.convex_toSet X).add_smul_sub_mem (t := s) hx₀ (hxm x hx) hs
  have hsegu := fun s hs => (Interval.convex_toSet V).add_smul_sub_mem (t := s)
    (hVm _ (Or.inr rfl) p hp) (hVm u (Or.inl hu) p hp) hs
  obtain ⟨hreg0, hreg1, -⟩ := NonlinearSys.dynModelFloat_dom hdom
  obtain ⟨c, hc, h⟩ := DynExpr.exists_eval_eq_taylor (e := f i)
    (fun s hs => (DynExpr.isRegularCheck_sound (hreg0 i)).2 _ (hsegx s hs) _ (hsegu s hs))
    fun v s hs => (DynExpr.isRegularCheck_sound (hreg1 i v)).2 _ (hsegx s hs) _ (hsegu s hs)
  have hH := (NonlinearSys.dynModelFloat_deriv_mem (f := f) hdom (fun _ => hsegx c hc)
    fun _ => hsegu c hc).2.2.2 i
  -- 3. the offsets, zero in the parameters
  set z : Vec ℝ (n + (m + q)) := Fin.append (x - toRealVec xs)
    ((Fin.append u p : Vec ℝ (m + q)) - Fin.append (toRealVec U.c) p) with hz
  have hzx : ∀ j : Fin n, z (Fin.castAdd _ j) = x j - toReal (xs j) := fun j => by
    simp only [hz, Fin.append_left]; rfl
  have hzu : ∀ j : Fin m, z (Fin.natAdd n (Fin.castAdd q j)) = u j - toReal (U.c j) := fun j => by
    simp only [hz, Fin.append_right, Pi.sub_apply, Fin.append_left]; rfl
  have hzp : ∀ k : Fin q, z (Fin.natAdd n (Fin.natAdd m k)) = 0 := fun k => by
    simp only [hz, Fin.append_right, Pi.sub_apply, sub_self]
  have hbound : ∀ j, |z j| ≤ toReal ((Fin.append Z₀.normMag (Fin.append
      (Recenter.recenter U).interval.normMag fun _ => zero) : Vec 𝕋 (n + (m + q))) j) := by
    intro j
    refine Fin.addCases (fun j => ?_) (fun j => Fin.addCases (fun j => ?_) (fun k => ?_) j) j
    · rw [hzx, Fin.append_left]
      exact aux_normMag (hZ0 _ hx) j
    · rw [hzu, Fin.append_right, Fin.append_left]
      exact aux_normMag (Zonotope.interval_contains _ (Zonotope.sub_center_mem_recenter hu)) j
    · rw [hzp, Fin.append_right, Fin.append_right, abs_zero, toReal_zero]
  -- the quadratic form at the Hessian on the segment
  have hquad := aux_quadratic (H := fun j l => maximum
      (absolute (((NonlinearSys.dynModelFloat prec n (m + q) f).hess X V i).inf j l))
      (absolute (((NonlinearSys.dynModelFloat prec n (m + q) f).hess X V i).sup j l)))
    (z := z) hbound fun j l => by
      have h := Real.Interval.mem_mat_iff.mp hH j l
      have h1 : toReal (((NonlinearSys.dynModelFloat prec n (m + q) f).hess X V i).inf j l) ≤ _ :=
        h.1
      have h2 : _ ≤ toReal (((NonlinearSys.dynModelFloat prec n (m + q) f).hess X V i).sup j l) :=
        h.2
      rw [toReal_maximum, toReal_absolute, toReal_absolute]
      exact abs_le_max_abs_abs h1 h2
  -- 4. what the linear terms leave is half the quadratic one
  rw [h]
  have hlin : ∑ v : Fin (n + (m + q)), ((f i).diff n v).eval (toRealVec xs)
        (Fin.append (toRealVec U.c) p) * z v
      = ∑ j : Fin n, ((f i).diff n j).eval (toRealVec xs) (Fin.append (toRealVec U.c) p)
          * (x j - toReal (xs j))
        + ∑ j : Fin m, ((f i).diff n (n + (j : ℕ))).eval (toRealVec xs)
          (Fin.append (toRealVec U.c) p) * (u j - toReal (U.c j)) := by
    rw [Fin.sum_univ_add, Fin.sum_univ_add]
    simp only [hzx, hzu, hzp, mul_zero, Finset.sum_const_zero, add_zero, Fin.val_castAdd,
      Fin.val_natAdd]
  rw [hlin, ← add_assoc ((f i).eval _ _), add_sub_cancel_left, abs_div, abs_two]
  show _ ≤ toReal (half _)
  rw [toReal_half]
  exact div_le_div_of_nonneg_right hquad zero_le_two

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
