module

public import CORALean.ContSet.Zonotope.Float.Instances
public import CORALean.ContSet.Zonotope.Float.Operations.ReduceUnderApproxSumCora

@[expose] public section

/-!
# `LinearSys.reachInnerStatesCora`

The state sets of CORA.cpp's `Inner` algorithm of `LinearSys::reach` (CORA's `reachInner` of a
linear system with the reduction `"sum"`) in its order, so that a run at the round-to-nearest scalar
is CORA.cpp's bit for bit on its lean backend: the initial set, then per step the set before mapped
by `e^{AΔt}`, the input `T B U` added and the sum reduced by `Zonotope.reduceUnderApproxSumCora`.
`e^{AΔt}` and `T = ∫₀^Δt e^{As} ds` (CORA.cpp's exponential of `[A I; 0 0]Δt`) are inputs.
Nearest only: no claim of an inner approximation.

## Inputs
* `X0` – initial set
* `eAt` – the matrix exponential `e^{AΔt}`
* `T` – the integral of `e^{As}` over a step
* `B` – input matrix
* `U` – input set, none for no input
* `ρ` – the order of the reduction
* `k` – the number of steps

## Output
* the state sets at the times `0, Δt, …, kΔt`
-/

-- Authors:       Claude Opus 5.5
-- Written:       17-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

namespace LinearSys

/-- The input of a step, `(T B) U`; none without an input set. -/
@[step_of LinearSys.reachInnerStatesCora]
def step_inputInnerCora (T : Mat 𝕋 n n) (B : Mat 𝕋 n m) (U : Option (Zonotope (Vec 𝕋 m))) :
    Option (Zonotope (Vec 𝕋 n)) :=
  U.map fun U => Mtimes.mtimes (ContSet := 𝒵[𝕋]) (matMulDown T B) U

/-- The `k` sets after `X`: each the one before mapped by `e^{AΔt}`, plus the input, reduced. -/
@[step_of LinearSys.reachInnerStatesCora]
def step_timePointsInnerCora (eAt : Mat 𝕋 n n) (TBU : Option (Zonotope (Vec 𝕋 n))) (ρ : ℕ) :
    ℕ → Zonotope (Vec 𝕋 n) → List (Zonotope (Vec 𝕋 n))
  | 0, _ => []
  | k + 1, X =>
    let mapped := Mtimes.mtimes (ContSet := 𝒵[𝕋]) eAt X
    let withInput := match TBU with
      | none => mapped
      | some V => Plus.plus mapped V
    let next := Zonotope.reduceUnderApproxSumCora withInput ρ
    next :: step_timePointsInnerCora eAt TBU ρ k next

end LinearSys


-- =====================================  MAIN DEFINITION  ====================================== --

def LinearSys.reachInnerStatesCora (X0 : Zonotope (Vec 𝕋 n)) (eAt T : Mat 𝕋 n n) (B : Mat 𝕋 n m)
    (U : Option (Zonotope (Vec 𝕋 m))) (ρ k : ℕ) : List (Zonotope (Vec 𝕋 n)) :=
  -- 1. the input of each step, `T B U`
  let TBU := LinearSys.step_inputInnerCora T B U
  -- 2. the initial set, then the sets at the step times
  X0 :: LinearSys.step_timePointsInnerCora eAt TBU ρ k X0

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
