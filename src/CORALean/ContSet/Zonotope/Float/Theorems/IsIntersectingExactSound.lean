module

public import CORALean.ContSet.Zonotope.Float.Operations.IsIntersectingExact
public import CORALean.ContSet.Zonotope.Float.Theorems.SeparatesSound

@[expose] public section

/-!
# A `false` from `Zonotope.isIntersectingExact` proves two zonotopes apart

One of the two directions separates the sets (`Zonotope.separates_sound`). The solver's norm and
directions are free: a wrong one can only turn a `false` into a `true`.

## Inputs
* `Z₁` – the first zonotope
* `Z₂` – the second zonotope
* `tol` – the tolerance
* `ν` – the solver's norm
* `y₁` – the direction of the norm's program
* `y₂` – the direction of the widest gap

## Hypotheses
* `h` – test returns false

## Conclusion
* every two points of the sets differ in some coordinate by more than `|tol|`
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Zonotope.isIntersectingExact_sound [ToRat 𝕋] {Z₁ Z₂ : Zonotope (Vec 𝕋 n)} {tol ν : 𝕋}
    {y₁ y₂ : Vec 𝕋 n} (h : Z₁.isIntersectingExact Z₂ tol ν y₁ y₂ = false) :
    ∀ x ∈ Z₁.toSet, ∀ x' ∈ Z₂.toSet, ∃ i, |toReal tol| < |x i - x' i| := by
  simp only [Zonotope.isIntersectingExact, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
    Bool.not_eq_false'] at h
  exact h.2.elim Zonotope.separates_sound Zonotope.separates_sound

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
