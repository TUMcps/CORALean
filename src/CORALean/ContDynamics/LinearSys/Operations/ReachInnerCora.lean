module

public import CORALean.ContDynamics.LinearSys.Operations.ReachInnerStatesCora

@[expose] public section

/-!
# `LinearSys.reachInnerCora`

CORA.cpp's `Inner` algorithm of `LinearSys::reach` (CORA's `reachInner` of a linear system with
the reduction `"sum"`) in its order, so that a run at the round-to-nearest scalar is CORA.cpp's bit
for bit on its lean backend: per step the set is mapped by `e^{AΔt}`, the input `T B U` added and
the sum reduced by `Zonotope.reduceUnderApproxSumCora`; the outputs are the images under `C` of
the initial set and the `k` sets after it. `e^{AΔt}` and `T = ∫₀^Δt e^{As} ds` (CORA.cpp's
exponential of `[A I; 0 0]Δt`) are inputs. Nearest only: no claim of an inner approximation.

## Inputs
* `X0` – initial set
* `eAt` – the matrix exponential `e^{AΔt}`
* `T` – the integral of `e^{As}` over a step
* `B` – input matrix
* `U` – input set, none for no input
* `C` – output matrix
* `ρ` – the order of the reduction
* `k` – the number of steps

## Output
* the output sets at the times `0, Δt, …, kΔt`
-/

-- Authors:       Claude Opus 5.5
-- Written:       17-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m p : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def LinearSys.reachInnerCora (X0 : Zonotope (Vec 𝕋 n)) (eAt T : Mat 𝕋 n n) (B : Mat 𝕋 n m)
    (U : Option (Zonotope (Vec 𝕋 m))) (C : Mat 𝕋 p n) (ρ k : ℕ) : List (Zonotope (Vec 𝕋 p)) :=
  -- 1. the state sets at the step times
  let R := LinearSys.reachInnerStatesCora X0 eAt T B U ρ k
  -- 2. the outputs
  R.map fun X => Mtimes.mtimes (ContSet := 𝒵[𝕋]) C X

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
