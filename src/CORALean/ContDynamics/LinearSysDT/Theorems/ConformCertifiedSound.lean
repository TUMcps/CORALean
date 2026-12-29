module

public import CORALean.ContDynamics.LinearSysDT.Operations.ConformCertified
public import CORALean.ContSet.Zonotope.Float.Theorems.MemNominalSet

@[expose] public section

/-!
# A certified measurement is one of the model

Whenever `conformCertified` answers `true`, the model has a run from the initial set about the
initial state of the test case, with inputs, disturbances and noise of their sets, whose output at
step `k` is the measured one, up to `tol` in every measured coordinate. With `tol` zero it is the
measured one. One measurement at a time, as `LinearSysDT.IsConformDyn`: no claim that one run
explains two of them.

## Inputs
* `sys` – system
* `X₀` – initial set, about the initial state of the test case
* `U` – input set, about the inputs of the test case
* `W` – disturbance set
* `V` – noise set
* `tol` – how far each output may miss the measured one
* `x0` – initial state of the test case
* `u` – inputs of the test case
* `k` – step
* `y` – measured outputs at that step, none where nothing was measured
* `hint` – factors of the sets that the solver found, none if it found none

## Hypotheses
* `h` – the answer is `true`

## Conclusion
* a run of the model has that output
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Matrix CORALean.Float SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A factor beyond the list is zero, so all are in the unit box. -/
private theorem aux_factor {a : Array ℚ} (h : (a.all fun v => (|v| ≤ 1 : Bool)) = true)
    (i : ℕ) : -- --- CONCL ---
    |((a.getD i 0 : ℚ) : ℝ)| ≤ 1 := by -- --- PROOF ---
  rw [Array.all_eq_true'] at h
  by_cases hi : i < a.size
  · have := h a[i] (Array.getElem_mem hi)
    simp only [decide_eq_true_eq] at this
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
    exact_mod_cast this
  · simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hi)]

/-- The point at the factors is one of the set. -/
private theorem aux_point {d : ℕ} (Z : Zonotope (Vec 𝕋 d)) {a : Array ℚ} (s : ℕ)
    (h : (a.all fun v => (|v| ≤ 1 : Bool)) = true) :
    (fun i : Fin d => (((LinearSysDT.step_point Z a s)[i] : ℚ) : ℝ)) ∈
      InflatedContSet.nominalSet Z := by
  refine Zonotope.mem_nominalSet_iff.mpr ⟨fun j => ((a.getD (s + j) 0 : ℚ) : ℝ),
    fun j => aux_factor h _, fun i => ?_⟩
  simp [LinearSysDT.step_point, ToRat.toReal_toRat]

/-- The image over the reals. -/
private theorem aux_image {d e : ℕ} (M : Mat 𝕋 d e) (v : Vector ℚ e) (i : Fin d) :
    (((LinearSysDT.step_image M v)[i] : ℚ) : ℝ) = (toRealMat M *ᵥ fun j => ((v[j] : ℚ) : ℝ)) i := by
  simp [LinearSysDT.step_image, Matrix.mulVec, dotProduct, toRealMat, ToRat.toReal_toRat]

/-- The moved point, less the vector. -/
private theorem aux_about {d : ℕ} (z : Vec 𝕋 d) (Z : Zonotope (Vec 𝕋 d)) (a : Array ℚ) (s : ℕ) :
    (fun i : Fin d => (((LinearSysDT.step_about z Z a s)[i] : ℚ) : ℝ)) - toRealVec z =
      fun i : Fin d => (((LinearSysDT.step_point Z a s)[i] : ℚ) : ℝ) := by
  funext i
  simp [LinearSysDT.step_about, toRealVec, ToRat.toReal_toRat]

/-- The certificate: some factors explain the measurement. -/
private theorem aux_some {sys : LinearSysDT 𝕋 n} {X₀ : Zonotope (Vec 𝕋 n)}
    {U : Zonotope (Vec 𝕋 sys.m)} {W : Zonotope (Vec 𝕋 sys.r)} {V : Zonotope (Vec 𝕋 sys.s)}
    {tol : 𝕋} {x0 : Vec 𝕋 n} {u : ℕ → Vec 𝕋 sys.m} {k : ℕ} {y : Fin sys.q → Option 𝕋}
    {hint : Option (Array ℚ)}
    (h : sys.conformCertified X₀ U W V tol x0 u k y hint = true) : -- --- CONCL ---
    ∃ a, LinearSysDT.step_explains tol y (sys.step_output X₀ U W V x0 u k a) a =
      true := by -- --- PROOF ---
  obtain ⟨a, -, ha⟩ := (Option.any_eq_true _ _).mp h
  rcases (Bool.or_eq_true _ _).mp ha with h1 | h2
  · exact ⟨a, h1⟩
  · obtain ⟨noise, -, h3⟩ := List.any_eq_true.mp h2
    exact ⟨_, h3⟩


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearSysDT.conformCertified_sound {sys : LinearSysDT 𝕋 n} {X₀ : Zonotope (Vec 𝕋 n)}
    {U : Zonotope (Vec 𝕋 sys.m)} {W : Zonotope (Vec 𝕋 sys.r)} {V : Zonotope (Vec 𝕋 sys.s)}
    {tol : 𝕋} {x0 : Vec 𝕋 n} {u : ℕ → Vec 𝕋 sys.m} {k : ℕ} {y : Fin sys.q → Option 𝕋}
    {hint : Option (Array ℚ)}
    (h : sys.conformCertified X₀ U W V tol x0 u k y hint = true) : -- --- CONCL ---
    ∃ (x : ℕ → Vec ℝ n) (v : ℕ → Vec ℝ sys.m) (w : ℕ → Vec ℝ sys.r) (z : Vec ℝ sys.s),
      x 0 - toRealVec x0 ∈ InflatedContSet.nominalSet X₀ ∧
      (∀ j, v j - toRealVec (u j) ∈ InflatedContSet.nominalSet U) ∧
      (∀ j, w j ∈ InflatedContSet.nominalSet W) ∧ z ∈ InflatedContSet.nominalSet V ∧
      (∀ j, x (j + 1) = toRealMat sys.A *ᵥ x j + toRealMat sys.B *ᵥ v j + toRealVec sys.c +
        toRealMat sys.E *ᵥ w j) ∧
      ∀ i, ∀ t ∈ y i, |(toRealMat sys.C *ᵥ x k + toRealMat sys.D *ᵥ v k + toRealVec sys.k +
        toRealMat sys.F *ᵥ z) i - toReal t| ≤ toReal tol := by -- --- PROOF ---
  obtain ⟨a, ha⟩ := aux_some h
  simp only [step_explains, Bool.and_eq_true] at ha
  obtain ⟨hbox, hout⟩ := ha
  -- the run of the factors
  refine ⟨fun j i => (((sys.step_state X₀ U W V x0 u a j)[i] : ℚ) : ℝ),
    fun j i => (((step_about (u j) U a (sys.step_start X₀ U W V j))[i] : ℚ) : ℝ),
    fun j i => (((step_point W a (sys.step_start X₀ U W V j + U.h))[i] : ℚ) : ℝ),
    fun i => (((step_point V a (sys.step_start X₀ U W V k + U.h + W.h))[i] : ℚ) : ℝ),
    ?_, fun j => ?_, fun j => aux_point W _ hbox, aux_point V _ hbox, fun j => ?_, fun i t ht => ?_⟩
  · exact (aux_about x0 X₀ a 0) ▸ aux_point X₀ 0 hbox
  · exact (aux_about (u j) U a _) ▸ aux_point U _ hbox
  -- one step
  · funext i
    simp only [step_state, Fin.getElem_fin, Vector.getElem_ofFn, Rat.cast_add, Pi.add_apply,
      toRealVec, ToRat.toReal_toRat]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (aux_image _ _ i)
      (aux_image _ _ i)) rfl) (aux_image _ _ i)
  -- the output
  · have hi := (List.all_eq_true.mp hout) i (List.mem_finRange i)
    rw [Option.mem_def.mp ht] at hi
    simp only [Option.all_some, decide_eq_true_eq] at hi
    have hr : |(((sys.step_output X₀ U W V x0 u k a)[i] : ℚ) : ℝ) - ((ToRat.toRat t : ℚ) : ℝ)| ≤
        ((ToRat.toRat tol : ℚ) : ℝ) := by exact_mod_cast hi
    rw [ToRat.toReal_toRat, ToRat.toReal_toRat] at hr
    refine le_of_eq_of_le (congrArg (fun r => |r - toReal t|) ?_) hr
    simp only [step_output, Fin.getElem_fin, Vector.getElem_ofFn,
      Rat.cast_add, Pi.add_apply, toRealVec, ToRat.toReal_toRat]
    exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (aux_image _ _ i)
      (aux_image _ _ i)) rfl) (aux_image _ _ i)).symm

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
