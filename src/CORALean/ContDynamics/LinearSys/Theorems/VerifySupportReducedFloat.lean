module

public import CORALean.ContDynamics.LinearSys.Operations.VerifySupportReducedFloat
public import CORALean.ContDynamics.LinearSys.Theorems.InputReachSelect
public import CORALean.ContDynamics.LinearSys.Theorems.OutputStatesClosed
public import CORALean.ContDynamics.LinearSys.Theorems.VerifySupportFuncFloat

@[expose] public section

/-!
# `LinearSys.verifySupportReducedFloat` is sound for the whole system

The verdict of the run on the states that the outputs see holds for the whole system: `true` that
every row holds over `[0, t_f]` for every initial state and every input, `false` that an initial
state and an input violate the returned row at the returned time. With `P` the selection of the
states, `P A = A' P` and `C = C' P` (`LinearSys.outputStates_closed`), so `P` carries runs to runs
with the same outputs, and every run of the selected states is approached by carried ones
(`LinearSys.inputReach_select`); a violation is strict, hence kept nearby.

## Inputs
* `sys` – linear system, its `A` the system matrix
* `c` – float center of the initial set
* `G` – float generators of the initial set
* `Bm` – float input matrix
* `uc` – float center of the input set
* `GU` – float generators of the input set
* `Cs` – float rows of the halfspaces in the output
* `Cm` – float output matrix
* `d` – float offsets of the halfspaces
* `tFinal` – float time horizon
* `minStep` – float smallest step size
* `fuel` – largest number of passes
* `cands` – rates to try for the growth bound, each with a weight of all states or none
* `steps` – number of steps of the first pass
* `shrink` – factor of the step size from pass to pass
* `window` – any time window per row

## Hypotheses
* `htf` – the horizon is nonnegative

## Conclusion
* that of `LinearSys.verifySupportFuncFloat_sound`, about the system with all states
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic Matrix NormedSpace

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m p r q k : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

omit [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] in
/-- The selected part of a matrix. -/
@[simp] private lemma aux_select {a b a' b' : ℕ} (M : Mat 𝕋 a b) (f : Fin a' → Fin a)
    (g : Fin b' → Fin b) :
    (LinearSys.step_selectMat M f g).sup = fun i j => M (f i) (g j) := by
  rw [LinearSys.step_selectMat, Interval.materialiseMat_eq]; rfl

/-- The selection of components as a matrix. -/
private lemma aux_selection {n' : ℕ} (f : Fin n' → Fin n) (x : Vec ℝ n) :
    (Matrix.of fun i j => if f i = j then (1 : ℝ) else 0) *ᵥ x = fun i => x (f i) := by
  funext i
  simp [Matrix.mulVec, dotProduct]

/-- A row that is small on small vectors: a strict bound at `y'` holds near `y'`. -/
private lemma aux_near {n' : ℕ} (l y' : Vec ℝ n') {a : ℝ} (h : a < l ⬝ᵥ y') :
    ∃ ε > 0, ∀ y : Vec ℝ n', ‖y - y'‖ < ε → a < l ⬝ᵥ y := by
  have hc : Continuous fun y : Vec ℝ n' => l ⬝ᵥ y := by fun_prop
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hc) y' h
  exact ⟨ε, hε, fun y hy => hb (by rwa [Metric.mem_ball, dist_eq_norm])⟩


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearSys.verifySupportReducedFloat_sound (sys : LinearSys 𝕋 n) (c : Vec 𝕋 n)
    (G : Mat 𝕋 n m) (Bm : Mat 𝕋 n q) (uc : Vec 𝕋 q) (GU : Mat 𝕋 q k) (Cs : Mat 𝕋 r p)
    (Cm : Mat 𝕋 p n) (d : Vec 𝕋 r) {tFinal : 𝕋} (minStep : 𝕋) (fuel : ℕ)
    (cands : List (𝕋 × Option (Mat 𝕋 n n))) (steps : ℕ) (shrink : 𝕋)
    (window : Fin r → ℚ × ℚ) (htf : 0 ≤ toReal tFinal) : -- --- CONCL ---
    let U := (fun β => toRealMat Bm *ᵥ (toRealVec uc + toRealMat GU *ᵥ β)) '' Set.Icc (-1) 1
    let res := LinearSys.verifySupportReducedFloat sys.A c G Bm uc GU Cs Cm d tFinal minStep fuel
      cands steps shrink window
    (res.verdict = some true →
      ∀ q (t : ℝ), 0 ≤ t → t ≤ toReal tFinal → ((window q).1 : ℝ) ≤ t → t ≤ ((window q).2 : ℝ) →
      ∀ b : Fin m → ℝ, (∀ j, |b j| ≤ 1) →
      ∀ y ∈ sys.inputReach (S := ExactSet) U t,
      ((toRealMat Cs * toRealMat Cm) *ᵥ (exp (t • toRealMat sys.A) *ᵥ
        (toRealVec c + toRealMat G *ᵥ b) + y)) q < toReal (d q))
    ∧ (res.verdict = some false →
      ∃ t q, res.falsification = some (t, q) ∧ 0 ≤ t ∧ t ≤ ToRat.toRat tFinal ∧
      (window q).1 ≤ t ∧ t ≤ (window q).2 ∧ ∃ b : Fin m → ℝ, (∀ j, |b j| ≤ 1) ∧
      ∃ y ∈ sys.inputReach (S := ExactSet) U t,
      toReal (d q) < ((toRealMat Cs * toRealMat Cm) *ᵥ (exp ((t : ℝ) • toRealMat sys.A) *ᵥ
        (toRealVec c + toRealMat G *ᵥ b) + y)) q) := by -- --- PROOF ---
  intro U res
  obtain ⟨hnd, hA, hC⟩ := LinearSys.outputStates_closed sys.A Cs Cm
  -- the selection `f` of the states
  simp only [res, LinearSys.verifySupportReducedFloat, aux_select, Interval.materialise_eq,
    Interval.point, id]
  set S := (LinearSys.outputStates sys.A Cs Cm).toArray with hS
  set f : Fin S.size → Fin n := fun i => S[i] with hf
  have hinj : Function.Injective f := fun i j hij => by
    have := (List.nodup_iff_injective_get.mp hnd) (a₁ := ⟨i, by simpa [hS] using i.2⟩)
      (a₂ := ⟨j, by simpa [hS] using j.2⟩) (by simpa [hf, hS] using hij)
    exact Fin.ext (congrArg Fin.val this)
  have hmem : ∀ i, f i ∈ LinearSys.outputStates sys.A Cs Cm := fun i => by simp [hf, hS]
  have hout : ∀ i ∉ Set.range f, i ∉ LinearSys.outputStates sys.A Cs Cm := fun i hi hin => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hin
    exact hi ⟨⟨j, by simpa [hS] using hj⟩, by simp [hf, hS]⟩
  let sys' : LinearSys 𝕋 S.size :=
    ⟨0, 0, 0, 0, fun i j => sys.A (f i) (f j), fun _ j => j.elim0, fun _ => zero,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun _ j => j.elim0, fun i => i.elim0⟩
  have hsound := LinearSys.verifySupportFuncFloat_sound sys' (fun i => c (f i))
    (fun i j => G (f i) j) (fun i j => Bm (f i) j) uc GU Cs (fun i j => Cm i (f j)) d minStep fuel
    (cands.map fun x => (x.1, x.2.map fun P => fun i j => P (f i) (f j))) steps shrink window htf
  -- as a matrix: `P A = A' P`, and the rows of the outputs are those of the selected states
  set P : Mat ℝ S.size n := Matrix.of fun i j => if f i = j then (1 : ℝ) else 0 with hPdef
  have hPA : P * toRealMat sys.A = toRealMat sys'.A * P := by
    ext i j
    have h₁ : (P * toRealMat sys.A) i j = toReal (sys.A (f i) j) :=
      congrFun (aux_selection f fun l => toRealMat sys.A l j) i
    rw [h₁, Matrix.mul_apply]
    by_cases hj : j ∈ Set.range f
    · obtain ⟨j, rfl⟩ := hj
      simp [hPdef, hinj.eq_iff, sys', toRealMat]
    -- a state outside enters no derivative of a selected one
    · rw [hA _ (hmem i) j (hout j hj)]
      refine (Finset.sum_eq_zero fun l _ => ?_).symm
      simp only [hPdef, Matrix.of_apply]
      rw [if_neg fun h => hj ⟨l, h⟩, mul_zero]
  have hrow : ∀ q (z : Vec ℝ n), ((toRealMat Cs * toRealMat Cm) *ᵥ z) q
      = ((toRealMat Cs * toRealMat fun i j => Cm i (f j)) *ᵥ (P *ᵥ z)) q := by
    intro q z
    rw [aux_selection]
    refine (Fintype.sum_of_injective f hinj _ _ (fun i hi => ?_) fun i => ?_).symm
    · have : (toRealMat Cs * toRealMat Cm) q i = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun j _ => hC i (hout i hi) q j
      exact mul_eq_zero_of_left this _
    · rfl
  -- the initial states and the inputs, selected
  have hx : ∀ b : Fin m → ℝ, toRealVec (fun i => c (f i)) + toRealMat (fun i j => G (f i) j) *ᵥ b
      = P *ᵥ (toRealVec c + toRealMat G *ᵥ b) := fun b => by rw [aux_selection]; rfl
  have hUeq : (fun β => toRealMat (fun i j => Bm (f i) j) *ᵥ (toRealVec uc + toRealMat GU *ᵥ β)) ''
      Set.Icc (-1) 1 = (fun x => P *ᵥ x) '' U := by
    simp only [U, Set.image_image, hPdef, aux_selection]; rfl
  have hUb : Bornology.IsBounded U :=
    (isCompact_Icc.image (by fun_prop)).isBounded
  simp only [hUeq, hx] at hsound
  -- the flow of the selected states on a selected state
  have hflow : ∀ (t : ℝ) (z : Vec ℝ n), 0 ≤ t → exp (t • toRealMat sys'.A) *ᵥ (P *ᵥ z)
      = P *ᵥ (exp (t • toRealMat sys.A) *ᵥ z) := fun t z ht => by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    exact congrArg (· *ᵥ z) (sys.inputReach_select sys' P hPA hUb ht).1.symm
  refine ⟨fun h q t ht0 htT hw1 hw2 b hb y hy => ?_, fun h => ?_⟩
  · -- a run of the whole system is carried to one of the selected states
    obtain ⟨-, hin, -⟩ := sys.inputReach_select sys' P hPA hUb ht0
    have := hsound.1 h q t ht0 htT hw1 hw2 b hb _ (hin y hy)
    rwa [hflow t _ ht0, ← Matrix.mulVec_add, ← hrow] at this
  · -- a violation of the selected states has carried runs nearby
    obtain ⟨t, q, hfa, ht0, htT, hw1, hw2, b, hb, y', hy', hviol⟩ := hsound.2 h
    have ht0' : (0 : ℝ) ≤ t := by exact_mod_cast ht0
    obtain ⟨-, -, hnear⟩ := sys.inputReach_select sys' P hPA hUb ht0'
    rw [hflow t _ ht0'] at hviol
    obtain ⟨ε, hε, hball⟩ := aux_near _ _ hviol
    obtain ⟨y, hy, hyε⟩ := hnear y' hy' ε hε
    refine ⟨t, q, hfa, ht0, htT, hw1, hw2, b, hb, y, hy, ?_⟩
    rw [hrow, Matrix.mulVec_add]
    exact hball _ (by rwa [add_sub_add_left_eq_sub])

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
