module

public import CORALean.ContSet.ContSet.Interfaces
public import CORALean.Global.Float.Interfaces

@[expose] public section

/-!
# `FlowTube`: the sets of a stay, step by step

The sets of a stay from `X₀` as a list of windows: per step the set over it, the set at its end, and
the start and end of the step, each rounded down and rounded up. `IsFlowTubeAt` says what they hold,
for any flow: real times `B i` that split the time from `a` on, every flow in the window `i` between
`B i` and `B (i + 1)` and in its end set at `B (i + 1)`, and the end of every stay in the invariant
after `a` and up to the horizon `H` in some window. The sets hold every flow, whether it keeps the
invariant or not; only the last statement speaks of the invariant, since the steps may stop at a set
outside of it.

## Inputs
* `Flow` – the flows `x` on `[0, T]`
* `inv` – invariant
* `H` – horizon
* `X₀` – start set
* `ws` – windows

## Output
* the windows, and the statement that they hold the flows from the start set
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float SoundFloatArithmetic ContSetLike


-- ========================================  MAIN TYPE  ========================================= --

/-- One step of a stay: the set over it, the set at its end, and the bounds of its start and end. -/
structure FlowWindow (S 𝕋 : Type) where
  set : S
  stop : S
  startDown : 𝕋
  startUp : 𝕋
  stopDown : 𝕋
  stopUp : 𝕋

variable {S 𝕋 : Type} {n : ℕ} [ContSetLike S (Vec ℝ n)] [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]

/-- The windows hold the flows from `X₀` between the times `B i` and `B (i + 1)`, from `B 0 = a`
on. -/
structure IsFlowTubeAt (Flow : ℝ → (ℝ → Vec ℝ n) → Prop) (inv : Set (Vec ℝ n)) (H : ℝ)
    (X₀ : Set (Vec ℝ n)) (a : ℝ) (ws : List (FlowWindow S 𝕋)) (B : ℕ → ℝ) : Prop where
  start : B 0 = a
  mono : Monotone B
  over (i : ℕ) (hi : i < ws.length) (T : ℝ) (x : ℝ → Vec ℝ n) (hx : Flow T x) (h₀ : x 0 ∈ X₀)
    (t : ℝ) (ht : t ∈ Set.Icc (B i) (B (i + 1))) (htT : t ≤ T) : x t ∈ toSet ws[i].set
  stop (i : ℕ) (hi : i < ws.length) (T : ℝ) (x : ℝ → Vec ℝ n) (hx : Flow T x) (h₀ : x 0 ∈ X₀)
    (hT : B (i + 1) ≤ T) : x (B (i + 1)) ∈ toSet ws[i].stop
  times (i : ℕ) (hi : i < ws.length) : toReal ws[i].startDown ≤ B i ∧ B i ≤ toReal ws[i].startUp ∧
    toReal ws[i].stopDown ≤ B (i + 1) ∧ ∀ t ≤ B (i + 1), t ≤ H → t ≤ toReal ws[i].stopUp
  cover (T : ℝ) (x : ℝ → Vec ℝ n) (hx : Flow T x) (h₀ : x 0 ∈ X₀) (haT : a < T) (hTH : T ≤ H)
    (hinv : ∀ t ∈ Set.Icc 0 T, x t ∈ inv) : ∃ i < ws.length, T ∈ Set.Icc (B i) (B (i + 1))

/-- There is a window, and the windows hold the flows from `X₀`, from the time `0` on. -/
def IsFlowTube (Flow : ℝ → (ℝ → Vec ℝ n) → Prop) (inv : Set (Vec ℝ n)) (H : ℝ)
    (X₀ : Set (Vec ℝ n)) (ws : List (FlowWindow S 𝕋)) : Prop :=
  0 < ws.length ∧ ∃ B : ℕ → ℝ, IsFlowTubeAt Flow inv H X₀ 0 ws B

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
