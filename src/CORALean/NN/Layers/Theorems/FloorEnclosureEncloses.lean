module

public import CORALean.NN.Layers.Operations.FloorEnclosure

@[expose] public section

/-!
# The floor enclosure is sound

Each branch is decided in ℚ, where a stored value is exact: an integer is its own floor, the stored
integer is the floor where it decodes to it, and else the floor lies in `(a - 1, a]`.

## Inputs
* none

## Hypotheses
* none

## Conclusion
* the enclosure brackets the real floor at every stored value
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float Float.FloatOps Float.SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- =======================================  MAIN THEOREM  ======================================= --

theorem floorEnclosure_encloses : -- --- CONCL ---
    (floorEnclosure (𝕋 := 𝕋)).Encloses fun t => (⌊t⌋ : ℝ) := by -- --- PROOF ---
  -- the floor over ℝ is the floor of the decoded value
  have hfl : ∀ a : 𝕋, ⌊toReal a⌋ = ⌊ToRat.toRat a⌋ := fun a => by
    rw [← ToRat.toReal_toRat a, Rat.floor_cast]
  have key : ∀ a : 𝕋, toReal ((floorEnclosure (𝕋 := 𝕋)).enclose a).inf ≤ ⌊toReal a⌋ ∧
      (⌊toReal a⌋ : ℝ) ≤ toReal ((floorEnclosure (𝕋 := 𝕋)).enclose a).sup := by
    intro a
    rw [hfl a]
    simp only [floorEnclosure]
    split_ifs with h1 h2
    · -- an integer
      have h : toReal a = (⌊ToRat.toRat a⌋ : ℝ) := by
        rw [← ToRat.toReal_toRat a]; exact_mod_cast h1.symm
      exact ⟨h.le, h.symm.le⟩
    · -- the stored integer is the floor
      have h : toReal (step_floorInt ⌊ToRat.toRat a⌋ : 𝕋) = (⌊ToRat.toRat a⌋ : ℝ) := by
        rw [← ToRat.toReal_toRat (step_floorInt ⌊ToRat.toRat a⌋ : 𝕋)]; exact_mod_cast h2
      exact ⟨h.le, h.symm.le⟩
    · -- the value itself, less one below
      rw [← hfl a]
      have h := subDown_le_sub a (one : 𝕋)
      rw [toReal_one] at h
      exact ⟨by linarith [Int.sub_one_lt_floor (toReal a)], Int.floor_le _⟩
  exact ⟨fun a => (key a).1, fun a => (key a).2⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
