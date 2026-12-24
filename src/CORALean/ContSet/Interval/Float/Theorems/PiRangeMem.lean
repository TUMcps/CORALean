module

public import CORALean.ContSet.Interval.Float.Operations.PiRange
public import CORALean.Global.Float.SoundFloatArithmetic
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# The enclosure of `π` holds `π`

`π` lies between the ends of `Interval.piRange` at every format: the sums of the bits are bounds
of the exact sum, which is `1.22 · 10⁻¹⁶` below `π`, less than the addend `3 · 2⁻⁵⁴`.

## Inputs
* none

## Hypotheses
* none

## Conclusion
* `π` lies between the two ends
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =======================================  MAIN THEOREM  ======================================= --

theorem Interval.piRange_mem : -- --- CONCL ---
    toReal (Interval.piRange (𝕋 := 𝕋)).inf ≤ Real.pi ∧
      Real.pi ≤ toReal (Interval.piRange (𝕋 := 𝕋)).sup := by -- --- PROOF ---
  have hh : ∀ j, toReal (half^[j] (one : 𝕋)) = 1 / 2 ^ j := fun j => by
    induction j with
    | zero => simp [toReal_one]
    | succ j ih => rw [Function.iterate_succ_apply', toReal_half, ih, pow_succ]; ring
  -- the sums rounded down and up, against the exact ones
  have hl : ∀ l : List ℕ, toReal (l.foldr (fun j s => addDown (half^[j] (one : 𝕋)) s) zero)
      ≤ (l.map fun j => (1 : ℝ) / 2 ^ j).sum := fun l => by
    induction l with
    | nil => simp [toReal_zero]
    | cons j l ih =>
      rw [List.foldr_cons, List.map_cons, List.sum_cons]
      exact (addDown_le_add _ _).trans (add_le_add (hh j).le ih)
  have hu : ∀ l : List ℕ, (l.map fun j => (1 : ℝ) / 2 ^ j).sum
      ≤ toReal (l.foldr (fun j s => addUp (half^[j] (one : 𝕋)) s) zero) := fun l => by
    induction l with
    | nil => simp [toReal_zero]
    | cons j l ih =>
      rw [List.foldr_cons, List.map_cons, List.sum_cons]
      exact (add_le_add (hh j).ge ih).trans (add_le_addUp _ _)
  -- the exact sum, against twenty digits of `π`
  have e : (([0, 1, 4, 7, 12, 13, 14, 15, 16, 17, 19, 20, 22, 24, 26, 30, 34, 39, 41, 42, 44,
      48, 49] : List ℕ).map fun j => (1 : ℝ) / 2 ^ j).sum = 884279719003555 / 2 ^ 49 := by norm_num
  have h1 := (hl _).trans_eq e
  have h2 := e.symm.trans_le (hu _)
  simp only [Interval.piRange, Interval.step_halfPi]
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  constructor
  · refine (addDown_le_add _ _).trans ((add_le_add h1 h1).trans ?_)
    norm_num
    linarith
  · refine le_trans (le_trans ?_ (add_le_add (add_le_add h2 h2) le_rfl))
      ((add_le_add (add_le_addUp _ _) (add_le_addUp _ _)).trans (add_le_addUp _ _))
    rw [hh, hh]
    norm_num
    linarith

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
