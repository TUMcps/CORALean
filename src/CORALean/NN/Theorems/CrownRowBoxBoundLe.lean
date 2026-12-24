module

public import CORALean.NN.Definitions.CrownRowLeast
public import CORALean.NN.Operations.CrownRowBoxBound
public import CORALean.NN.Layers.Theorems.Real.CrownBoxLe

@[expose] public section

/-!
# The lower bound of a row over a box holds

The row on the box at its worst point (`crown_box_le`), and the gap at `|x| ≤ |x₀| + r`.

## Inputs
* `ρ` – the row on the inputs
* `x₀` – the box's center
* `r` – the box's radius
* `x` – a point of the box

## Hypotheses
* `hg` – the gap is not negative
* `hx` – the point lies in the box

## Conclusion
* the bound is at most the row's least value at `x`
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

theorem CrownRow.boxBound_le (ρ : CrownRow 𝕋 n) (x₀ r : Vec 𝕋 n) {x : Vec ℝ n}
    (hg : ∀ j, 0 ≤ toReal (ρ.gap j)) (hx : ∀ j, |x j - toReal (x₀ j)| ≤ toReal
      (r j)) : -- --- CONCL ---
    toReal (ρ.boxBound x₀ r) ≤ ρ.least x := by -- --- PROOF ---
  -- CORA.cpp's value `v` and the allowance `w` taken from it
  set v := addDown (subDown (dotDown ρ.row x₀) (dotUp (fun j => absolute (ρ.row j)) r)) ρ.const
    with hvdef
  set w := addUp ρ.slack (dotUp ρ.gap fun j => addUp (absolute (x₀ j)) (r j)) with hw
  -- the row on the box at its worst point
  have hbox := CORALean.Real.crown_box_le (fun j => toReal (ρ.row j)) (fun j => toReal (x₀ j))
    (fun j => toReal (r j)) x hx
  -- CORA.cpp's value, rounded down
  have hv1 : toReal v ≤ ∑ j, toReal (ρ.row j) * toReal (x₀ j)
      - ∑ j, |toReal (ρ.row j)| * toReal (r j) + toReal ρ.const := by
    have h1 := le_dotUp (fun j => absolute (ρ.row j)) r
    simp only [toReal_absolute] at h1
    linarith [addDown_le_add (subDown (dotDown ρ.row x₀) (dotUp (fun j => absolute (ρ.row j)) r))
      ρ.const, subDown_le_sub (dotDown ρ.row x₀) (dotUp (fun j => absolute (ρ.row j)) r),
      dotDown_le ρ.row x₀]
  -- the gap at `|x| ≤ |x₀| + r`
  have hgx : ∑ j, toReal (ρ.gap j) * |x j|
      ≤ toReal (dotUp ρ.gap fun j => addUp (absolute (x₀ j)) (r j)) := by
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) (le_dotUp _ _)
    refine mul_le_mul_of_nonneg_left ?_ (hg j)
    have h1 := add_le_addUp (absolute (x₀ j)) (r j)
    rw [toReal_absolute] at h1
    have h2 : |x j| ≤ |toReal (x₀ j)| + |x j - toReal (x₀ j)| := by
      have := abs_add_le (toReal (x₀ j)) (x j - toReal (x₀ j))
      simpa using this
    linarith [hx j]
  have hs := add_le_addUp ρ.slack (dotUp ρ.gap fun j => addUp (absolute (x₀ j)) (r j))
  have hfin := subDown_le_sub v w
  show toReal (subDown v w) ≤ _
  unfold CrownRow.least
  linarith

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
