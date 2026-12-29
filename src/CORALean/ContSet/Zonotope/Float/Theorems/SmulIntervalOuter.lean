module

public import CORALean.ContSet.Zonotope.Float.Operations.SmulInterval
public import CORALean.ContSet.Zonotope.Float.Theorems.Basic
public import CORALean.ContSet.Zonotope.Float.Theorems.MtimesOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.PlusOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.UnitIntervalMulOuter

@[expose] public section

/-!
# `[a, b] Z` holds every multiple

`s z ∈ [a, b] Z` for `s ∈ [a, b]` and `z ∈ Z`: with the stored middle `m` and radius `r`,
`s z = m z + ((s - m) / r) (r z)` and `|s - m| ≤ r`.

## Inputs
* `Z` – zonotope
* `a` – lower end
* `b` – upper end
* `s` – factor
* `z` – point

## Hypotheses
* `ha` – the factor is at least the lower end
* `hb` – the factor is at most the upper end
* `hz` – a point of the zonotope

## Conclusion
* the multiple lies in the product
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic Matrix

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The stored multiple of the identity maps by its factor. -/
private theorem aux_diag_mulVec (m : 𝕋) (z : Vec ℝ n) :
    toRealMat (diagonalBlock fun _ : Fin n => m) *ᵥ z = toReal m • z := by
  funext i
  simp [Matrix.mulVec, dotProduct, toRealMat, toReal_diagonalBlock, Matrix.diagonal_apply,
    toRealVec]


-- =======================================  MAIN THEOREM  ======================================= --

theorem Zonotope.smul_mem_smulInterval (Z : Zonotope (Vec 𝕋 n)) {a b : 𝕋} {s : ℝ}
    (ha : toReal a ≤ s) (hb : s ≤ toReal b) {z : Vec ℝ n} (hz : z ∈ Z.toSet) : -- --- CONCL ---
    s • z ∈ (Zonotope.smulInterval a b Z).toSet := by -- --- PROOF ---
  rw [Zonotope.smulInterval, Zonotope.materialise_eq]
  set m := halfUp (addUp a b)
  set r := maximum (subUp b m) (subUp m a) with hr
  -- the radius holds the distance of the factor to the middle
  have h : |s - toReal m| ≤ toReal r := by
    have h1 := sub_le_subUp b m
    have h2 := sub_le_subUp m a
    rw [hr, toReal_maximum, abs_le]
    exact ⟨by linarith [le_max_right (toReal (subUp b m)) (toReal (subUp m a))],
      by linarith [le_max_left (toReal (subUp b m)) (toReal (subUp m a))]⟩
  -- the two images
  have hM := Zonotope.mtimes_outer (diagonalBlock fun _ => m) Z ⟨z, hz, rfl⟩
  have hR := Zonotope.mtimes_outer (diagonalBlock fun _ => r) Z ⟨z, hz, rfl⟩
  simp only [aux_diag_mulVec] at hM hR
  -- `s = m + σ r` with `|σ| ≤ 1`
  obtain ⟨σ, hσ, he⟩ : ∃ σ : ℝ, |σ| ≤ 1 ∧ s - toReal m = σ * toReal r := by
    rcases eq_or_ne (toReal r) 0 with h0 | h0
    · exact ⟨0, by simp, by simpa [h0] using h⟩
    · exact ⟨(s - toReal m) / toReal r, by
        rw [abs_div, div_le_one (abs_pos.mpr h0)]
        exact h.trans (le_abs_self _), (div_mul_cancel₀ _ h0).symm⟩
  have hs : s • z = toReal m • z + σ • (toReal r • z) := by
    rw [smul_smul, ← he, ← add_smul]
    congr 1
    ring
  rw [hs]
  exact Zonotope.plus_outer _ _ (Set.add_mem_add hM (Zonotope.unitIntervalMul_outer _ hσ hR))

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
