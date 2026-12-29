module

public import CORALean.ContSet.PolyZonotope.Float.Operations.NewtonTestTerms
public import Mathlib.Data.Rat.Defs

@[expose] public section

/-!
# A common zero of polynomials, certified by a candidate

The candidate itself is a zero in the box `[-1, 1]ᴺ`, or one of the radii `2⁻³⁰`, `2⁻²⁰` and `2⁻¹²`
passes `newtonTestTerms` about it. All of the hint is free: the candidate `a`, the free variables
`ind` and the approximate inverse `C`; a missing entry is zero, a missing variable fails.

## Inputs
* `F` – the polynomials, by their terms
* `a` – candidate
* `ind` – the variables that are free
* `C` – approximate inverse, row by row

## Output
* true when a common zero in the box is proved
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {N K : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def zeroCertified (F : Fin K → List ((Fin N → ℕ) × ℚ)) (a : Array ℚ) (ind : Array ℕ)
    (C : Array (Array ℚ)) : Bool :=
  let v : Fin N → ℚ := fun l => a.getD l 0
  -- the candidate is a zero
  (((∀ l, |v l| ≤ 1) ∧ ∀ i, ((F i).map fun t => t.2 * ∏ j, v j ^ t.1 j).sum = 0 : Bool)) ||
    if h : ∀ k : Fin K, ind.getD k N < N then
      [1 / 2 ^ 30, 1 / 2 ^ 20, 1 / 2 ^ 12].any
        (newtonTestTerms F v (fun k => ⟨ind.getD k N, h k⟩) fun i k => (C.getD i #[]).getD k 0)
    else false

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
