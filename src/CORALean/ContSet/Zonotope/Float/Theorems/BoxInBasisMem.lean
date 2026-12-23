module

public import CORALean.ContSet.Zonotope.Float.Operations.BoxInBasis
public import CORALean.ContSet.Zonotope.Float.Theorems.MemGeneratorError
public import CORALean.ContSet.Zonotope.Float.Theorems.MemNominalSet
public import CORALean.ContSet.Interval.Float.Theorems.PlusOuter

@[expose] public section

/-!
# `Zonotope.boxInBasis` holds the points of the box

With `w k = ρ k β k` the point is `c + P w`; the stored generators fall short of `ρ k P·k` by gaps
that the error box holds.

## Inputs
* `Z` – zonotope
* `P` – basis
* `ρ` – half-widths
* `w` – coordinates
* `z` – point
* `e` – error

## Hypotheses
* `hw` – the coordinates are within the half-widths
* `he` – the error is in the error box
* `hz` – the point is the center plus the coordinates in the basis

## Conclusion
* the point with its error is in the result
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Pointwise Matrix FloatOps SoundFloatArithmetic InflatedContSet

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Zonotope.mem_boxInBasis (Z : Zonotope (Vec 𝕋 n)) (P : Mat 𝕋 n n) (ρ : Vec 𝕋 n)
    {w z e : Vec ℝ n} (hw : ∀ k, |w k| ≤ toReal (ρ k)) (he : e ∈ Z.I_error.toSet)
    (hz : ∀ i, z i = toReal (Z.c i) + ∑ k, toReal (P i k) * w k) : -- --- CONCL ---
    z + e ∈ (Z.boxInBasis P ρ).toSet := by -- --- PROOF ---
  -- the coordinates as coefficients over `ρ`
  set β : Fin n → ℝ := fun k => if toReal (ρ k) = 0 then 0 else w k / toReal (ρ k) with hβ
  have hβle : ∀ k, |β k| ≤ 1 := fun k => by
    simp only [hβ]
    split_ifs with h0
    · simp
    · have hpos : 0 < toReal (ρ k) := lt_of_le_of_ne (le_trans (abs_nonneg _) (hw k)) (Ne.symm h0)
      rw [abs_div, abs_of_pos hpos, div_le_one hpos]
      exact hw k
  have hwβ : ∀ k, w k = toReal (ρ k) * β k := fun k => by
    simp only [hβ]
    split_ifs with h0
    · have := hw k
      rw [h0] at this
      simpa using abs_nonpos_iff.mp this
    · field_simp
  -- what the stored point at `β` falls short by
  have hshort : (fun i => ∑ k, (toReal (ρ k) * toReal (P i k)
        - toReal (mulDown (ρ k) (P i k))) * β k)
      ∈ (Zonotope.generatorError fun i k =>
        subUp (mulUp (ρ k) (P i k)) (mulDown (ρ k) (P i k))).toSet := by
    refine Zonotope.mem_generatorError (fun i k => ?_) hβle
    have h1 := mulDown_le_mul (ρ k) (P i k)
    have h2 := mul_le_mulUp (ρ k) (P i k)
    have h3 := sub_le_subUp (mulUp (ρ k) (P i k)) (mulDown (ρ k) (P i k))
    rw [abs_le]
    constructor <;> linarith
  -- the two add up to the point
  refine ⟨_, Zonotope.mem_nominalSet_iff.mpr ⟨β, hβle, fun _ => rfl⟩, e + _,
    Interval.plus_outer _ _ ⟨e, he, _, hshort, rfl⟩, ?_⟩
  funext i
  have hsplit : ∑ k, (toReal (ρ k) * toReal (P i k) - toReal (mulDown (ρ k) (P i k))) * β k
      = ∑ k, toReal (P i k) * w k - ∑ k, toReal (mulDown (ρ k) (P i k)) * β k := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [hwβ k]; ring
  show toReal (Z.c i) + ∑ k, toReal (mulDown (ρ k) (P i k)) * β k
      + (e i + ∑ k, (toReal (ρ k) * toReal (P i k) - toReal (mulDown (ρ k) (P i k))) * β k)
    = z i + e i
  rw [hsplit, hz i]
  ring

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
