module

public import CORALean.ContDynamics.LinearSys.Definitions.IsReachStepNear
public import CORALean.ContDynamics.LinearSys.Theorems.IsReachStateNearPost
public import CORALean.ContSet.Zonotope.Float.Theorems.AddMemPlus

@[expose] public section

/-!
# The sets of a later step hold the flow and the input's share

The sets `LinearSys.postNear` returns after a state that holds the flow and the input's share.

## Inputs
* `sys` – linear system
* `Δt` – step size
* `x₀` – start state
* `u₀` – constant input
* `V` – input set
* `wf` – whether the algorithm is wrapping-free
* `k` – number of the step
* `st` – state
* `e` – stored exponential of the step
* `E` – enclosure of the exponential
* `ρ` – zonotope order

## Hypotheses
* `hΔt` – positive step size
* `hV` – bounded input set
* `h` – state after step `k`
* `hE` – `E` holds `e^{AΔt}`

## Conclusion
* sets of step `k + 1`
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic ContSet ContSetLike Pointwise Matrix
open NormedSpace (exp)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearSys.isReachStepNear_post (sys : LinearSys 𝕋 n) {Δt : 𝕋} (hΔt : 0 < toReal Δt)
    {x₀ u₀ : Vec ℝ n} {V : Set (Vec ℝ n)} (hV : Bornology.IsBounded V) {wf : Bool} {k : ℕ}
    {st : LinearSys.ReachStateNear 𝕋 n} (h : sys.IsReachStateNear Δt x₀ u₀ V wf k st)
    (e : Mat 𝕋 n n) {E : Interval (Mat 𝕋 n n)}
    (hE : exp (toReal Δt • Scalar.toRealMat sys.A) ∈ E.toSet) (ρ : ℕ) : -- --- CONCL ---
    sys.IsReachStepNear Δt x₀ u₀ V (k + 1) (LinearSys.postNear e E ρ wf st) := by -- --- PROOF ---
  obtain ⟨d, τ, -, h1, h2, -, h3, -, -⟩ := sys.isReachStateNear_post hΔt hV h e hE ρ
  intro w hw
  have e1 : ∀ y : Vec ℝ n, y + w = (y - d) + (d + w) := fun y => by abel
  refine ⟨fun s hs1 hs2 => ?_, ?_⟩
  · rw [e1]; exact Zonotope.add_mem_plus (h1 s hs1 hs2) (h3 w hw)
  · rw [e1]; exact Zonotope.add_mem_plus h2 (h3 w hw)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
