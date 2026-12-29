module

public import CORALean.ContDynamics.NonlinearSys.Operations.OutputSetFloat
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynModelFloatEncloses
public import CORALean.ContSet.Conversion.Float.Theorems.IntervalZonotopeContains
public import CORALean.ContSet.Conversion.Float.Theorems.ZonotopeIntervalContains
public import CORALean.ContSet.Zonotope.Float.Theorems.CompactZerosExact

@[expose] public section

/-!
# The float output set contains the outputs of the states and inputs of the sets

For every state of `R` and input of `U` the value of the output equation lies in
`NonlinearSys.outputSetFloat`: the second-order expansion of the trees at the centers, with the
Hessians over the boxes (`dynModelFloat_encloses`).

## Inputs
* `p` – the tuning of the elementary functions
* `g` – the tree of each output
* `R` – the set of the states
* `U` – the set of the inputs
* `x` – a state of `R`
* `u` – an input of `U`

## Hypotheses
* `hx` – `x` lies in `R`
* `hu` – `u` lies in `U`

## Conclusion
* the value of the output equation lies in every output set that the function returns
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float ContSet ContSetLike Plus Matrix SoundFloatArithmetic FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m r : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

omit [ToRat 𝕋] in
/-- A float check of membership means membership. -/
private theorem aux_inside {k : ℕ} {I : Interval (Vec 𝕋 k)} {c : Vec 𝕋 k}
    (h : NonlinearSys.step_insideFloat I c = true) : toRealVec c ∈ I.toSet := by
  intro i
  simp only [NonlinearSys.step_insideFloat, List.all_eq_true, List.mem_finRange, Bool.and_eq_true,
    forall_const] at h
  exact ⟨toReal_le_of_le (h i).1, toReal_le_of_le (h i).2⟩

omit [ToRat 𝕋] in
/-- A shifted set holds the deviation from the shift. -/
private theorem aux_shift {k : ℕ} {Z : Zonotope (Vec 𝕋 k)} {z : Vec ℝ k} (v : Vec 𝕋 k)
    (hz : z ∈ Z.toSet) : z - toRealVec v ∈ (Z ⊞ Zonotope.point (-v)).toSet := by
  have h := Plus.plus_outer (S := Zonotope (Vec 𝕋 k)) _ _ (Set.add_mem_add hz
    (show toRealVec (-v) ∈ (Zonotope.point (-v)).toSet by
      rw [Zonotope.toSet_point]; exact rfl))
  rwa [toRealVec_neg, ← sub_eq_add_neg] at h

omit [ToRat 𝕋] in
/-- A point of a box is no larger in magnitude than its `normMag`. -/
private theorem aux_abs_le {k : ℕ} {I : Interval (Vec 𝕋 k)} {y : Vec ℝ k} (hy : y ∈ I.toSet)
    (j : Fin k) : |y j| ≤ toReal (I.normMag j) := by
  obtain ⟨h1, h2⟩ := hy j
  rw [Interval.normMag, toReal_maximum, toReal_absolute, toReal_absolute]
  exact abs_le_max_abs_abs h1 h2

omit [ToRat 𝕋] in
/-- The deviations from the centers are bounded by `dz`. -/
private theorem aux_abs_dz {X : Interval (Vec 𝕋 n)} {U : Interval (Vec 𝕋 m)} (xs : Vec 𝕋 n)
    (us : Vec 𝕋 m) {x : Vec ℝ n} {u : Vec ℝ m} (hx : x ∈ X.toSet)
    (hu : u ∈ U.toSet) : -- --- CONCL ---
    ∀ j, |Fin.append (x - toRealVec xs) (u - toRealVec us) j|
      ≤ toReal ((Fin.append (Interval.plus X (Interval.point (-xs))).normMag
        (Interval.plus U (Interval.point (-us))).normMag : Vec 𝕋 (n + m)) j) := by -- --- PROOF ---
  -- each block is the deviation from its center, which lies in the box shifted by it
  have hsub : ∀ {k : ℕ} {Y : Interval (Vec 𝕋 k)} (ys : Vec 𝕋 k) {y : Vec ℝ k}, y ∈ Y.toSet →
      y - toRealVec ys ∈ (Interval.plus Y (Interval.point (-ys))).toSet := by
    intro k Y ys y hy
    have hn : -toRealVec ys ∈ (Interval.point (α := Vec 𝕋 k) (-ys)).toSet := by
      have h := Interval.mem_point (α := Vec 𝕋 k) (-ys)
      have he : (RealImage.realImage (α := Vec 𝕋 k) (-ys) : Vec ℝ k) = -toRealVec ys :=
        funext fun i => toReal_neg (ys i)
      rwa [he] at h
    rw [sub_eq_add_neg]
    exact Interval.plus_outer Y _ (Set.add_mem_add hy hn)
  refine Fin.addCases (fun j => ?_) (fun j => ?_)
  · simpa using aux_abs_le (hsub xs hx) j
  · simpa using aux_abs_le (hsub us hu) j


-- =======================================  MAIN THEOREM  ======================================= --

/-- The float output set holds the value of the output equation at every state of `R` and input
of `U`. -/
theorem NonlinearSys.outputSetFloat_outer {p : ℕ} {g : Fin r → DynExpr 𝕋}
    {R : Zonotope (Vec 𝕋 n)} {U : Zonotope (Vec 𝕋 m)} {x : Vec ℝ n} {u : Vec ℝ m}
    (hx : x ∈ R.toSet) (hu : u ∈ U.toSet) : -- --- CONCL ---
    ∀ Y ∈ NonlinearSys.outputSetFloat p g R U,
      (fun i => (g i).eval x u) ∈ Y.toSet := by -- --- PROOF ---
  intro Y hY
  replace hY : NonlinearSys.outputSetFloat p g R U = some Y := Option.mem_def.mp hY
  -- 1. the guards
  unfold NonlinearSys.outputSetFloat at hY
  split at hY
  swap
  · simp at hY
  rename_i hn
  dsimp only at hY
  split at hY
  · simp at hY
  rename_i hg
  rw [Bool.not_eq_true, Bool.not_eq_false', Bool.and_eq_true, Bool.and_eq_true,
    List.all_eq_true] at hg
  obtain ⟨⟨hcx, hcu⟩, hdom⟩ := hg
  simp only [Interval.materialise_eq, Option.some.injEq] at hY hcx hcu hdom
  subst hY
  rw [Zonotope.compactZeros_exact]
  -- 2. the states and inputs in their boxes, the centers in them too
  have hxX : x ∈ R.interval.toSet := Zonotope.interval_contains R hx
  have huU : u ∈ U.interval.toSet := Zonotope.interval_contains U hu
  have hxs : toRealVec R.c ∈ R.interval.toSet := aux_inside hcx
  have hus : toRealVec U.c ∈ U.interval.toSet := aux_inside hcu
  -- 3. per output, the expansion of its tree at the centers
  set fm : Fin r → NonlinearSys.FloatHessModel 𝕋 n m :=
    fun i => NonlinearSys.step_outputModelFloat p g i with hfm
  have henc : ∀ i, (fm i).Encloses
      ({ f := fun x u _ => (g i).eval x u, q := 0, g := fun _ _ => 0 } : NonlinearSys n m) :=
    fun i => NonlinearSys.dynModelFloat_encloses (p := p) (n := n) (m := m) (f := fun _ => g i)
      (sys := { f := fun x u _ => (g i).eval x u, q := 0, g := fun _ _ => 0 }) fun _ _ => rfl
  -- a component of an output's model is the output: its Jacobians, Hessians and expansion
  have hrow : ∀ i, ∃ Jx ∈ ((fm i).jacX (Interval.point R.c) (Interval.point U.c)).toSet,
      ∃ Ju ∈ ((fm i).jacU (Interval.point R.c) (Interval.point U.c)).toSet,
      ∃ H : Fin n → Mat ℝ (n + m) (n + m),
        (∀ k, H k ∈ ((fm i).hess R.interval U.interval k).toSet) ∧
        ∀ k, (g i).eval x u - (g i).eval (toRealVec R.c) (toRealVec U.c)
          = (Jx *ᵥ (x - toRealVec R.c)) k + (Ju *ᵥ (u - toRealVec U.c)) k
            + Fin.append (x - toRealVec R.c) (u - toRealVec U.c)
              ⬝ᵥ (H k *ᵥ Fin.append (x - toRealVec R.c) (u - toRealVec U.c)) / 2 := by
    intro i
    have he := henc i
    have hd := hdom i (List.mem_finRange i)
    rw [Bool.and_eq_true] at hd
    obtain ⟨Jx, hJx, Ju, hJu, H, hH, heq⟩ := he.taylor_mem _ _ R.c U.c hd.1 hd.2 hxs hus x hxX
      u huU
    exact ⟨Jx, hJx, Ju, hJu, H, hH, fun k => by
      simpa only [Pi.sub_apply, Pi.add_apply] using congrFun heq k⟩
  choose Jx hJx Ju hJu H hH heq using hrow
  set row : Fin n := ⟨0, hn⟩ with hrowdef
  -- 4. the value at the centers, in the box of the value
  have hv : (fun i => (g i).eval (toRealVec R.c) (toRealVec U.c)) ∈
      (⟨fun i => ((fm i).f
          (Interval.point R.c) (Interval.point U.c)).inf row,
        fun i => ((fm i).f
          (Interval.point R.c) (Interval.point U.c)).sup row⟩ : Interval (Vec 𝕋 r)).toSet := by
    intro i
    have he := henc i
    have hd := hdom i (List.mem_finRange i)
    rw [Bool.and_eq_true] at hd
    exact he.f_mem _ _ hd.2 _ (Interval.mem_point (α := Vec 𝕋 n) R.c) _
      (Interval.mem_point (α := Vec 𝕋 m) U.c) row
  -- the Jacobian matrices of the rows, and their boxes
  set MJx : Mat ℝ r n := fun i => Jx i row with hMJx
  set MJu : Mat ℝ r m := fun i => Ju i row with hMJu
  set Px := Interval.point (α := Vec 𝕋 n) R.c with hPx
  set Pu := Interval.point (α := Vec 𝕋 m) U.c with hPu
  set IJx : Interval (Mat 𝕋 r n) :=
    ⟨fun i => ((fm i).jacX Px Pu).inf row, fun i => ((fm i).jacX Px Pu).sup row⟩ with hIJx
  set IJu : Interval (Mat 𝕋 r m) :=
    ⟨fun i => ((fm i).jacU Px Pu).inf row, fun i => ((fm i).jacU Px Pu).sup row⟩ with hIJu
  have h0 := Interval.zonotope_contains _ hv
  have hX := Mtimes.mtimes_outer (𝕄 := ℐ[𝕋]) (ContSet := 𝒵[𝕋]) IJx (R ⊞ Zonotope.point (-R.c))
    (Set.mem_biUnion (x := MJx) (fun ij => hJx ij.1 (row, ij.2))
      (Set.mem_image_of_mem _ (aux_shift R.c hx)))
  have hU := Mtimes.mtimes_outer (𝕄 := ℐ[𝕋]) (ContSet := 𝒵[𝕋]) IJu (U ⊞ Zonotope.point (-U.c))
    (Set.mem_biUnion (x := MJu) (fun ij => hJu ij.1 (row, ij.2))
      (Set.mem_image_of_mem _ (aux_shift U.c hu)))
  -- 5. the remainder, in `[-l, l]`: `dz` bounds the deviations, `Hb` the Hessians
  set dz : Vec 𝕋 (n + m) :=
    Fin.append (Interval.plus R.interval (Interval.point (-R.c))).normMag
      (Interval.plus U.interval (Interval.point (-U.c))).normMag with hdzdef
  have hdz : ∀ j, |Fin.append (x - toRealVec R.c) (u - toRealVec U.c) j| ≤ toReal (dz j) :=
    aux_abs_dz R.c U.c hxX huU
  set Hbox := fun i => (fm i).hess R.interval U.interval row with hHbox
  set Hb : Fin r → Fin (n + m) → Fin (n + m) → 𝕋 := fun i a b =>
    maximum (absolute ((Hbox i).inf a b)) (absolute ((Hbox i).sup a b)) with hHb
  set l : Vec 𝕋 r := fun i => half (bilinUp dz (Hb i) dz) with hl
  set q : Vec ℝ r := fun i => Fin.append (x - toRealVec R.c) (u - toRealVec U.c)
    ⬝ᵥ (H i row *ᵥ Fin.append (x - toRealVec R.c) (u - toRealVec U.c)) / 2 with hq
  have hR : q ∈ (Interval.zonotope (⟨-l, l⟩ : Interval (Vec 𝕋 r))).toSet := by
    refine Interval.zonotope_contains _ fun i => ?_
    -- the entries of the Hessian are within the magnitudes of its box
    have hHm : ∀ a b, |H i row a b| ≤ toReal (Hb i a b) := by
      intro a b
      have h := hH i row (a, b)
      simp only [Entrywise.entry_mat] at h
      rw [hHb]
      dsimp only
      rw [toReal_maximum, toReal_absolute, toReal_absolute]
      exact abs_le_max_abs_abs h.1 h.2
    -- so half the quadratic form is within half its upper bound
    obtain ⟨h1, h2⟩ := abs_le.mp (abs_bilin_le_bilinUp hdz hdz hHm)
    refine ⟨?_, ?_⟩
    · show toReal (neg (l i)) ≤ q i
      rw [toReal_neg, hl, hq]
      dsimp only
      rw [toReal_half]
      linarith
    · show q i ≤ toReal (l i)
      rw [hl, hq]
      dsimp only
      rw [toReal_half]
      linarith
  -- 6. the value is the sum of the four parts
  have hid : (fun i => (g i).eval x u) = (fun i => (g i).eval (toRealVec R.c) (toRealVec U.c))
      + MJx *ᵥ (x - toRealVec R.c) + MJu *ᵥ (u - toRealVec U.c) + q := by
    funext i
    have h := heq i row
    simp only [Pi.add_apply, hq, hMJx, hMJu, Matrix.mulVec] at h ⊢
    linarith
  rw [hid]
  exact Plus.plus_outer (S := Zonotope (Vec 𝕋 r)) _ _ (Set.add_mem_add
    (Plus.plus_outer (S := Zonotope (Vec 𝕋 r)) _ _ (Set.add_mem_add
      (Plus.plus_outer (S := Zonotope (Vec 𝕋 r)) _ _ (Set.add_mem_add h0 hX)) hU)) hR)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
