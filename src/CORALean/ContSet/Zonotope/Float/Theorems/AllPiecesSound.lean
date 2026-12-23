module

public import CORALean.ContSet.Zonotope.Float.Operations.AllPieces
public import CORALean.ContSet.Zonotope.Float.Theorems.Basic
public import CORALean.ContSet.Zonotope.Float.Theorems.SplitLongestGenOuter
public import CORALean.ContSet.Conversion.Float.Theorems.ZonotopeIntervalContains

@[expose] public section

/-!
# Every point of a zonotope is in a box that passed the test of `allPieces`

The halves of `Zonotope.splitLongestGen` cover the zonotope, and each is in its box.

## Inputs
* `Z` – zonotope
* `test` – test of a box
* `d` – largest number of halvings of a piece
* `x` – point

## Hypotheses
* `h` – the test passes on the pieces
* `hx` – the point is in the zonotope

## Conclusion
* a box that holds the point passes the test
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Zonotope.exists_box_of_allPieces {Z : Zonotope (Vec 𝕋 n)}
    {test : Interval (Vec 𝕋 n) → Bool} {d : ℕ} (h : Zonotope.allPieces test d Z = true)
    {x : Vec ℝ n} (hx : x ∈ Z.toSet) : -- --- CONCL ---
    ∃ B : Interval (Vec 𝕋 n), test B = true ∧ x ∈ B.toSet := by -- --- PROOF ---
  have hbox : ∀ Z : Zonotope (Vec 𝕋 n), x ∈ Z.toSet → x ∈ Z.interval.materialise.toSet :=
    fun Z hx => by rw [Interval.materialise_eq]; exact Zonotope.interval_contains Z hx
  induction d generalizing Z with
  | zero => exact ⟨_, h, hbox Z hx⟩
  | succ d ih =>
    rw [Zonotope.allPieces, Bool.or_eq_true, Bool.and_eq_true, Zonotope.materialise_eq,
      Zonotope.materialise_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · exact ⟨_, h, hbox Z hx⟩
    · exact (Zonotope.splitLongestGen_outer Z hx).elim (ih h1) (ih h2)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
