module

public import CORALean.HybridDynamics.Definitions.FlowTube
public import CORALean.HybridDynamics.Operations.StepTimeFloat

@[expose] public section

/-!
# `flowTubeFloat`

The windows of a stay from a step of its flow: full steps of `Δt` up to the horizon `H`, the last
one as long as the rest, or up to the first set outside of the invariant. The times are products
`k Δt`, bounded on both sides, not a running sum. A last step is shorter only where the rest is less
than `(1 - 2⁻³⁰) Δt`, so that a rounding of `H` does not change its enclosure.

## Inputs
* `step` – full step from a state: the set over it, the set at its end, the state after it
* `last` – step of a given length from a state: the set over it and the set at its end
* `exit` – test after which the stay ends
* `Δt` – step size
* `H` – horizon
* `X₀` – start set
* `fuel` – number of steps at most
* `s₀` – start state

## Output
* the windows of the stay; none if a step fails or the fuel is spent
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {S σ 𝕋 : Type} [FloatOps 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The steps from the step `k` on, from the state `s` at `k Δt`. -/
@[step_of flowTubeFloat]
def step_flowTubeLoop (step : σ → Option ((S × S) × σ)) (last : 𝕋 → σ → Option (S × S))
    (exit : S → Bool) (Δt H : 𝕋) : ℕ → ℕ → σ → Option (List (FlowWindow S 𝕋))
  | 0, _, _ => none                                                 -- the fuel is spent
  | f + 1, k, s =>
    let a : 𝕋 × 𝕋 := stepTimeFloat k Δt                             -- k Δt
    if le H a.1 then some [] else                                    -- the horizon is reached
    let rest := subUp H a.1                                          -- H - k Δt
    if ltStrict rest (mulDown (subDown one (half^[30] one)) Δt) then
      (last rest s).map fun o => [⟨o.1, o.2, a.1, a.2, H, H⟩]        -- a last shorter step
    else match step s with
      | none => none                                                 -- a full step
      | some (o, s') =>
        let b : 𝕋 × 𝕋 := stepTimeFloat (k + 1) Δt
        let w : FlowWindow S 𝕋 := ⟨o.1, o.2, a.1, a.2, b.1, b.2⟩
        if exit o.1 then some [w] else                               -- outside of the invariant
        (step_flowTubeLoop step last exit Δt H f (k + 1) s').map fun ws => w :: ws


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The windows of the stay from `X₀`, whose state is `s₀`, up to `H` or up to `exit`. -/
def flowTubeFloat (step : σ → Option ((S × S) × σ)) (last : 𝕋 → σ → Option (S × S))
    (exit : S → Bool) (Δt H : 𝕋) (X₀ : S) (fuel : ℕ) (s₀ : σ) :
    Option (List (FlowWindow S 𝕋)) :=
  match step_flowTubeLoop step last exit Δt H fuel 0 s₀ with
  | none => none
  | some [] => some [⟨X₀, X₀, zero, zero, zero, zero⟩]               -- no time left
  | some ws => some ws

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
