module

public import CORALean.NN.Layers.Operations.PolyRelaxationOfBracket
public import CORALean.NN.Layers.Operations.BracketError
public import CORALean.Global.Float.SoundFloatArithmetic
public import CORALean.NN.Layers.Theorems.EvalPolyShiftConst

@[expose] public section

/-!
# The recentered polynomial is within the bracket's radius

## Inputs
* `c` – fit coefficients
* `lo` – lower end of the error bracket
* `hi` – upper end of the error bracket
* `y` – the value of the activation
* `t` – the point

## Hypotheses
* `h1` – the value minus the fit is at least `lo`
* `h2` – and at most `hi`

## Conclusion
* the value is within `bracketError` of the recentered fit
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float Float.FloatOps Float.SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem abs_sub_shiftConst_le (c : Fin (n + 1) → 𝕋) {lo hi : 𝕋} {y t : ℝ}
    (h1 : toReal lo ≤ y - Real.evalPoly (fun k => toReal (c k)) t)
    (h2 : y - Real.evalPoly (fun k => toReal (c k)) t ≤ toReal hi) : -- --- CONCL ---
    |y - Real.evalPoly (fun k => toReal (shiftConst c (bracketShift lo hi) k)) t|
      ≤ toReal (bracketError (c 0) lo hi) := by -- --- PROOF ---
  rw [evalPoly_shiftConst, sub_add_eq_sub_sub]
  generalize y - Real.evalPoly (fun k => toReal (c k)) t = z at h1 h2 ⊢
  generalize c 0 = c0
  -- the moved ends, rounded outward
  have hlo := subDown_le_sub (addUp c0 (bracketShift lo hi)) c0
  have hhi := sub_le_subUp (addUp c0 (bracketShift lo hi)) c0
  have hA := sub_le_subUp hi (subDown (addUp c0 (bracketShift lo hi)) c0)
  have hB := sub_le_subUp (subUp (addUp c0 (bracketShift lo hi)) c0) lo
  -- each end of the max covers one end of the moved bracket
  have hmA := le_max_left (toReal (subUp hi (subDown (addUp c0 (bracketShift lo hi)) c0)))
    (toReal (subUp (subUp (addUp c0 (bracketShift lo hi)) c0) lo))
  have hmB := le_max_right (toReal (subUp hi (subDown (addUp c0 (bracketShift lo hi)) c0)))
    (toReal (subUp (subUp (addUp c0 (bracketShift lo hi)) c0) lo))
  rw [bracketError, toReal_maximum, abs_le]
  exact ⟨by linarith, by linarith⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
