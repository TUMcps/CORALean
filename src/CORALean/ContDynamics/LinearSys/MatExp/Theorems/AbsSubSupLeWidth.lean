module

public import CORALean.ContSet.Interval.Float.Theorems.Basic
public import CORALean.Global.Float.SoundFloatArithmetic

@[expose] public section

/-!
# A matrix of a box is within the width of its upper end

Entry by entry, with the width rounded up: how a box becomes a point matrix and a radius.

## Inputs
* `I` – float box
* `X` – real matrix
* `j` – row
* `k` – column

## Hypotheses
* `hX` – the matrix lies in the box

## Conclusion
* the entry's distance from the upper end is at most the width, rounded up
-/

-- Authors:       Claude Opus 5.5, Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem MatExp.abs_sub_sup_le_width {I : Interval (Mat 𝕋 n n)} {X : Mat ℝ n n}
    (hX : X ∈ I.toSet) (j k : Fin n) : -- --- CONCL ---
    |(X - toRealMat I.sup) j k| ≤ |toReal (subUp (I.sup j k) (I.inf j k))| := by -- --- PROOF ---
  obtain ⟨h1, h2⟩ := (Interval.mem_mat_iff.mp hX) j k
  have h3 := sub_le_subUp (I.sup j k) (I.inf j k)
  rw [Matrix.sub_apply, abs_of_nonpos (by simp only [toRealMat]; linarith)]
  simp only [toRealMat]
  exact le_trans (by linarith) (le_abs_self _)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
