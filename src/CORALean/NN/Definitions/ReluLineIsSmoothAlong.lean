module

public import CORALean.NN.Operations.ReluLineAtSlope
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-!
# Where the line of a neuron has no kink

The line has a kink at a bound that is zero, at a crossing neuron where the two ends `-a l` and
`u - a u` of `h` are equal (so at the chord, `a = u / (u - l)`), and at a generator's entry that is
zero, through `|g|`. The proposition excludes them at `t`, for numbers that move with `s`. An entry
that stays zero is free, and so is a neuron that is carried on or whose numbers do not move.

## Inputs
* `p` – whether the neuron is carried on
* `a` – its slope
* `c` – its center
* `q` – the number of generators
* `g` – its entries of the generators
* `t` – the place

## Output
* the proposition that the line has no kink
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Topology


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The line of a neuron has no kink at `t`: the neuron is carried on, or its bounds, the ends of
its `h` and its entries are away from the kinks, or it does not move near `t`. -/
def ReluLine.IsSmoothAlong (p : Bool) (a c : ℝ → ℝ) {q : ℕ} (g : ℝ → Fin q → ℝ) (t : ℝ) : Prop :=
  let L := ReluLine.atSlope p (a t) (c t) (g t)
  p = true ∨
    (L.l ≠ 0 ∧ L.u ≠ 0 ∧ (L.cross → L.u - a t * L.u ≠ -(a t * L.l) ∧
      ∀ j, g t j ≠ 0 ∨ ∀ᶠ s in 𝓝 t, g s j = 0)) ∨
    ∀ᶠ s in 𝓝 t, a s = a t ∧ c s = c t ∧ g s = g t

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
