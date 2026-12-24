module

public import CORALean.ContSet.Zonotope.Float.Instances
public import CORALean.ContSet.Zonotope.Float.Operations.IsOriginStored

@[expose] public section

/-!
# A stored origin holds `0` alone

Where `Zonotope.isOriginStored` succeeds every point of the zonotope is `0`.

## Inputs
* `Z` – zonotope
* `x` – point

## Hypotheses
* `h` – test succeeds
* `hx` – point in the zonotope

## Conclusion
* point is `0`
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Zonotope.eq_zero_of_isOriginStored {Z : Zonotope (Vec 𝕋 n)} (h : Z.isOriginStored = true)
    {x : Vec ℝ n} (hx : x ∈ Z.toSet) : -- --- CONCL ---
    x = 0 := by -- --- PROOF ---
  rw [Zonotope.isOriginStored, Bool.and_eq_true] at h
  have h1 := fun i => List.all_eq_true.1 h.1 i (List.mem_finRange i)
  have h2 := fun j i => List.all_eq_true.1 (List.all_eq_true.1 h.2 j (List.mem_finRange j)) i
    (List.mem_finRange i)
  simp only [Bool.and_eq_true] at h1 h2
  have le0 : ∀ {a : 𝕋}, le a zero = true → toReal a ≤ 0 := fun h => by
    simpa [toReal_zero] using toReal_le_of_le h
  have ge0 : ∀ {a : 𝕋}, le zero a = true → 0 ≤ toReal a := fun h => by
    simpa [toReal_zero] using toReal_le_of_le h
  -- center, generators and error box are `0`
  obtain ⟨y, ⟨β, hβ, hy⟩, z, hz, rfl⟩ := hx
  have hc : (InflatedContSet.nominal Z : Real.Zonotope (Vec ℝ n)).c = 0 := funext fun i =>
    le_antisymm (le0 (h1 i).1.1.1) (ge0 (h1 i).1.1.2)
  have hG : ∀ j, (InflatedContSet.nominal Z : Real.Zonotope (Vec ℝ n)).G j = 0 := fun j =>
    funext fun i => le_antisymm (le0 (h2 j i).1) (ge0 (h2 j i).2)
  have hy0 : y = 0 := by
    rw [hy, hc, zero_add]; exact Finset.sum_eq_zero fun j _ => by rw [hG, smul_zero]
  have hz0 : z = 0 := funext fun i =>
    le_antisymm ((hz i).2.trans (le0 (h1 i).2)) ((ge0 (h1 i).1.2).trans (hz i).1)
  show y + z = 0
  rw [hy0, hz0, add_zero]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
