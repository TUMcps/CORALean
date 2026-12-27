module

public import CORALean.NN.Definitions.ReluLine
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Real.Basic

@[expose] public section

/-!
# The line of a neuron of a zonotope at a slope

The bounds of the neuron are `l = c - ∑ⱼ |gⱼ|`, `u = c + ∑ⱼ |gⱼ|`. Where they cross zero,
`relu(x) - a x` is convex with the value `0` at `0`, so for `a` in `[0, 1]` it lies in `[0, h]` with
`h = max(-a l, u - a u)`. Elsewhere the ReLU is `0` or the identity and `h = 0`, as for a neuron
that is carried on.

## Inputs
* `p` – whether the neuron is carried on
* `a` – the slope where it crosses zero
* `c` – its center
* `q` – the number of generators
* `g` – its entries of the generators

## Output
* the bounds and the line
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- =====================================  MAIN DEFINITION  ====================================== --

open Classical in
noncomputable def ReluLine.atSlope (p : Bool) (a c : ℝ) {q : ℕ} (g : Fin q → ℝ) :
    ReluLine ℝ Prop :=
  let l := c - ∑ j, |g j|
  let u := c + ∑ j, |g j|
  let cross := p = false ∧ l < 0 ∧ 0 < u
  { l, u, cross
    slope := if cross then a else if p = false ∧ l < 0 then 0 else 1
    gap := if cross then max (-(a * l)) (u - a * u) else 0 }

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
