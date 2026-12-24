module

public import CORALean.ContDynamics.LinearSys.Definitions.StepMatricesNear
public import CORALean.ContDynamics.LinearSys.Operations.ExpSquaringFloat
public import CORALean.ContDynamics.LinearSys.Operations.HalvingsFloat
public import CORALean.ContDynamics.LinearSys.Operations.TaylorMatricesFloat
public import CORALean.ContSet.Interval.Float.Operations.MaterialiseMat
public import CORALean.Global.Float.RatUp

@[expose] public section

/-!
# The matrices of one step in CORA.cpp's order

The remainder bound and the correction matrices of `LinearSys.taylorMatricesFloat`, a certified
enclosure of `e^{AΔt}` by scaling and squaring, and the terms `A^i Δt^(i+1) / (i+1)!` as CORA.cpp
stores them: the powers `A^(i-1) A`, the coefficients `Δt^i / i! · Δt / (i+1)`. The terms are
approximations, no bound; none is returned for a step that is not positive, an order below `2`, or
a step that needs more than `128` halvings.

## Inputs
* `sys` – linear system
* `Δt` – step size
* `η` – Taylor order

## Output
* matrices of the step
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The stored terms `A^i Δt^(i+1) / (i+1)!`, `i = 0 … η`. -/
@[step_of LinearSys.stepMatricesNear]
def LinearSys.step_seriesTerms (A : Mat 𝕋 n n) (Δt : 𝕋) (η : ℕ) : List (Mat 𝕋 n n) :=
  let first : Mat 𝕋 n n := fun i j => mulUp (if i = j then one else zero) Δt
  let r := (List.range η).foldl (fun (s : Mat 𝕋 n n × 𝕋 × List (Mat 𝕋 n n)) i =>
    let v := divUp (mulUp s.2.1 Δt) (ratUp ((i + 2 : ℕ) : ℚ))
    let P := s.1
    ((Interval.point (matMulUp P A)).materialiseMat.inf, v,
      (Interval.point fun i j => mulUp (P i j) v).materialiseMat.inf :: s.2.2)) (A, Δt, [first])
  r.2.2.reverse


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The matrices of a step, none outside the domain. -/
def LinearSys.stepMatricesNear (sys : LinearSys 𝕋 n) (Δt : 𝕋) (η : ℕ) :
    Option (LinearSys.StepMatricesNear 𝕋 n) := do
  if !(ltStrict zero Δt && decide (2 ≤ η)) then none
  let T ← sys.taylorMatricesFloat Δt η
  let s ← sys.halvingsFloat Δt
  let L := (LinearSys.step_seriesTerms sys.A Δt η).toArray
  pure ⟨(Interval.point T.W).materialiseMat.inf, T.F, T.G,
    (sys.expSquaringFloat Δt Δt 16 s).materialiseMat,
    fun i => L.getD i fun _ _ => zero⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
