module

public import CORALean.ContDynamics.LinParamSys.Operations.InputSeriesConstFloat
public import CORALean.ContDynamics.LinParamSys.Theorems.ExpDiffMemTieFloat
public import CORALean.ContDynamics.LinParamSys.Theorems.MemInputSeriesFloat
public import CORALean.ContDynamics.LinParamSys.Theorems.StepSeriesFloatEncloses
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.NormUpperBoundFloat
public import CORALean.ContSet.Interval.Real.Theorems.NormLeAbsMax

@[expose] public section

/-!
# The input solution for constant parameters encloses the true one

At a constant matrix the products of its values are its powers, which `stepSeriesFloat` holds for
any number of generators; `mem_inputSeriesFloat` and `expDiff_mem_tieFloat` do the rest.

## Inputs
* `B` – input matrix, if any
* `c` – constant offset
* `U` – set of the inputs
* `uTrans` – constant input
* `M` – matrix zonotope of the system
* `r` – step
* `k` – intermediate order
* `η` – Taylor order
* `order` – zonotope order
* `A` – matrix
* `u` – input signal
* `x` – solution from the origin

## Hypotheses
* `hA` – matrix in the matrix zonotope
* `hu` – input integrable
* `hU0` – input set holds the origin
* `huU` – input values in the set about `uTrans`
* `hxc` – run continuous
* `hx` – solution of `x' = A x + B u + c` from the origin

## Conclusion
* the solution lies over the step in the chord of the constant part, its curvature and the input
  set, and at the end in the input set; `F` holds what the exponential leaves to its chord
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic NormedSpace MeasureTheory
open scoped Matrix

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinParamSys.mem_inputSeriesConstFloat {B : Option (Mat 𝕋 n m)} {c : Vec 𝕋 n}
    {U : Zonotope (Vec 𝕋 m)} {uTrans : Vec 𝕋 m} {M : Zonotope (Mat 𝕋 n n)} {r : 𝕋}
    {k η order : ℕ} {A : Mat ℝ n n} (hA : A ∈ M.toSet)
    {u : ℝ → Vec ℝ m} (hu : ∀ a b, IntervalIntegrable u volume a b)
    (hU0 : (0 : Vec ℝ m) ∈ U.toSet)
    (huU : ∀ s ∈ Set.Icc 0 (toReal r), u s - (fun j => toReal (uTrans j)) ∈ U.toSet)
    {x : ℝ → Vec ℝ n} (hxc : ContinuousOn x (Set.Icc 0 (toReal r)))
    (hx : ∀ s ∈ Set.Icc 0 (toReal r), x s = ∫ σ in (0:ℝ)..s,
      (A *ᵥ x σ + ((B.elim 0 toRealMat) *ᵥ u σ + fun i => toReal (c i)))) : -- --- CONCL ---
    ∀ res ∈ LinParamSys.inputSeriesConstFloat B c U uTrans M r k η order,
      (∀ t ∈ Set.Icc 0 (toReal r), ∃ τ ∈ res.1.trans.toSet, ∃ κ ∈ res.1.correction.toSet,
        ∃ τ' ∈ res.1.trans.toSet, ∃ z ∈ res.1.input.toSet,
          x t = (t / toReal r) • τ + κ + (z - τ')) ∧
      x (toReal r) ∈ res.1.input.toSet ∧
      ∀ t ∈ Set.Icc 0 (toReal r), ∃ F ∈ res.2.toSet,
        exp (t • A) = 1 + (t / toReal r) • (exp (toReal r • A) - 1) + F := by -- --- PROOF ---
  intro res hres
  simp only [LinParamSys.inputSeriesConstFloat, Option.mem_def, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hres
  obtain ⟨S, hS, I, hI, rfl⟩ := hres
  obtain ⟨hr, hEnc⟩ := LinParamSys.stepSeriesFloat_encloses M r k η S hS
  have hS' := hEnc A hA
  have hnorm : ‖A‖ ≤ toReal (MatExp.normUpperBound M.matInterval) :=
    (Real.Interval.norm_le_absMax (Zonotope.matInterval_contains _ hA)).trans
      (MatExp.norm_absMax_le_normUpperBound _)
  -- the products of the constant matrix are its powers
  have hP : ∀ (s : List ℝ) (k : ℕ), s.length = k →
      (s.map fun _ => toReal r • A).prod = (toReal r • A) ^ k := fun s k hs => by
    rw [List.map_const', List.prod_replicate, hs]
  obtain ⟨X, hX, hrem⟩ := hS'.rem_subset
  have h := LinParamSys.mem_inputSeriesFloat (A := fun _ => A) hr
    (fun _ _ _ _ => intervalIntegrable_const) (fun _ => hnorm)
    (fun k hk s hs => by rw [hP s _ hs]; exact hS'.zono_mem k hk)
    (fun k hk s hs => by rw [hP s _ hs]; exact hS'.int_mem k hk)
    (by have := hS'.two_le; omega) ⟨X, fun _ => hX, hrem⟩ hu hU0 huU hxc hx I hI
  refine ⟨h.1, h.2, fun t ht => ⟨_, hS'.expDiff_mem_tieFloat (θ := t / toReal r)
    (div_nonneg ht.1 hr.le) ((div_le_one hr).mpr ht.2), ?_⟩⟩
  rw [smul_smul, div_mul_cancel₀ _ hr.ne']
  abel

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
