module

public import CORALean.Global.Tensor
public import Mathlib.Data.Real.Basic

@[expose] public section

/-!
# `HybridSystem`: stays and jumps, whatever the flows and the guards are

A hybrid automaton as the reach queue sees it: in each location the stays `(τ, x)` it admits, and
between locations the jumps `(ℓ, x) → (ℓ', y)`, guard and reset in one relation. `HybridAutomaton`
(linear flows) and automata with nonlinear flows are instances, so the queue is proven once.
`IsRunAt` is a run that lasts exactly `t`: a stay, or a stay and a jump and a run from there. With
`dw`, every stay before a jump has a positive length, the runs that a `checkFlow` filter answers for
(`HybridAutomaton.IsRunUntilDwell`).

## Inputs
* `L` – location type
* `n` – dimension

## Output
* the system and its runs
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- ========================================  MAIN TYPE  ========================================= --

/-- The stays and the jumps of a hybrid system with the locations `L` over `ℝⁿ`. -/
structure HybridSystem (L : Type) (n : ℕ) where
  /-- `x` on `[0, τ]` is a stay in the location. -/
  IsStay : L → ℝ → (ℝ → Vec ℝ n) → Prop
  /-- The state in the first location may jump to the state in the second. -/
  IsJump : L → Vec ℝ n → L → Vec ℝ n → Prop

/-- A run of the length `t` from a location and state to a location and state; every stay before a
jump is positive if `dw`. -/
inductive HybridSystem.IsRunAt {L : Type} {n : ℕ} (H : HybridSystem L n) (dw : Bool) :
    ℝ → L → Vec ℝ n → L → Vec ℝ n → Prop where
  | stay {ℓ : L} {τ : ℝ} {x : ℝ → Vec ℝ n} (h : H.IsStay ℓ τ x) (hτ : 0 ≤ τ) :
      H.IsRunAt dw τ ℓ (x 0) ℓ (x τ)
  | jump {ℓ ℓ₁ ℓ' : L} {τ t : ℝ} {x : ℝ → Vec ℝ n} {y z : Vec ℝ n} (h : H.IsStay ℓ τ x)
      (hτ : 0 ≤ τ) (hdw : dw = true → 0 < τ) (hjump : H.IsJump ℓ (x τ) ℓ₁ y)
      (rest : H.IsRunAt dw t ℓ₁ y ℓ' z) : H.IsRunAt dw (τ + t) ℓ (x 0) ℓ' z

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
