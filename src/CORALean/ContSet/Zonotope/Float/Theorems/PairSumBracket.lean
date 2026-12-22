module

public import CORALean.Global.Float.HalfRounded
public import CORALean.ContSet.Zonotope.Float.Operations.LinComb

@[expose] public section

/-!
# A paired-sum column brackets its exact value between the two directed roundings

Halving is exact, so the directed addition is the only rounding, and a surplus
column is copied and does not round at all.

## Inputs
* `g₁` – first generator block
* `g₂` – second generator block
* `k` – pairing index

## Hypotheses
* none

## Conclusion
* exact paired sum lies between the two roundings
-/

-- Authors:       Claude Opus 5
-- Written:       19-August-2026
-- Last update:   05-September-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {h₁ h₂ : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

/-- A paired-sum column brackets its exact value between the two directed
roundings: halving is exact, so the directed addition is the only rounding, and
a surplus column is copied and does not round at all. -/
theorem Zonotope.pairSum_bracket (g₁ : Fin h₁ → 𝕋) (g₂ : Fin h₂ → 𝕋) (k : Fin h₁) : -- --- CONCL ---
    toReal (Zonotope.pairSum halfDown addDown g₁ g₂ k)
        ≤ Real.Zonotope.pairSum (fun j => toReal (g₁ j)) (fun j => toReal (g₂ j)) k
      ∧ Real.Zonotope.pairSum (fun j => toReal (g₁ j)) (fun j => toReal (g₂ j)) k
        ≤ toReal (Zonotope.pairSum halfUp addUp g₁ g₂ k) := by -- --- PROOF ---
  simp only [Zonotope.pairSum, Real.Zonotope.pairSum]
  by_cases hk : (k : ℕ) < h₂
  · rw [dif_pos hk, dif_pos hk, dif_pos hk, smul_eq_mul]
    exact ⟨by linarith [addDown_le_add (g₁ k) (g₂ ⟨k, hk⟩),
        halfDown_le (addDown (g₁ k) (g₂ ⟨k, hk⟩))],
      by linarith [add_le_addUp (g₁ k) (g₂ ⟨k, hk⟩), le_halfUp (addUp (g₁ k) (g₂ ⟨k, hk⟩))]⟩
  · rw [dif_neg hk, dif_neg hk, dif_neg hk]
    exact ⟨le_refl _, le_refl _⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
