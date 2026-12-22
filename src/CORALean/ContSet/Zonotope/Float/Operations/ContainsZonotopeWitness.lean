module

public import CORALean.ContSet.Zonotope.Float.Operations.Basic
public import CORALean.ContSet.Interval.Float.Interval
public import CORALean.Global.Float.Interfaces

@[expose] public section

/-!
# `Zonotope.containsZonotopeWitness`: `Z₁ ⊆ Z₂` from a witness, checked exactly

The `'approx:st'` conditions (Sadraddini and Tedrake) for a witness the caller supplies, with no
slack demanded: `G₁ = G₂ Γ`, `c₁ - c₂ = G₂ β`, every row sum `|βₖ| + ∑ⱼ |Γₖⱼ|` at most one, and the
error box of `Z₁` inside that of `Z₂`. The stored numbers are decoded to ℚ (`ToRat`) and every
condition is decided there, so equality and a row sum of exactly one pass: a zonotope is certified
inside itself with `Γ = I`, `β = 0`, which `containsZonotope` (strict slack) refuses. A witness that
only holds up to rounding is refused; `false` refutes nothing.

## Inputs
* `Z₂` – outer zonotope
* `Z₁` – inner zonotope
* `Γ` – witness matrix, `Z₂.h × Z₁.h`
* `β` – witness shift of the centers

## Output
* true when the witness proves the inner zonotope inside the outer
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def Zonotope.containsZonotopeWitness (Z₂ Z₁ : Zonotope (Vec 𝕋 n)) (Γ : Mat 𝕋 Z₂.h Z₁.h)
    (β : Vec 𝕋 Z₂.h) : Bool :=
  let q : 𝕋 → ℚ := ToRat.toRat
  -- 1. `G₁ = G₂ Γ`, exactly
  ((List.finRange n).all fun i => (List.finRange Z₁.h).all fun j =>
      (q (Z₁.G j i) = ∑ k, q (Z₂.G k i) * q (Γ k j) : Bool))
    -- 2. `c₁ - c₂ = G₂ β`, exactly
    && ((List.finRange n).all fun i =>
      (q (Z₁.c i) - q (Z₂.c i) = ∑ k, q (Z₂.G k i) * q (β k) : Bool))
    -- 3. row sums of `[β, Γ]` at most one
    && ((List.finRange Z₂.h).all fun k => (|q (β k)| + ∑ j, |q (Γ k j)| ≤ 1 : Bool))
    -- 4. the error boxes nest
    && ((List.finRange n).all fun i =>
      (q (Z₂.I_error.inf i) ≤ q (Z₁.I_error.inf i)
        ∧ q (Z₁.I_error.sup i) ≤ q (Z₂.I_error.sup i) : Bool))

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
