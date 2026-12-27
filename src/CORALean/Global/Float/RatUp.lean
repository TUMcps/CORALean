module

public import CORALean.ContSet.Interval.Float.Interval
public import CORALean.Global.Float.SoundFloatArithmetic
public import Mathlib.Data.Rat.Defs
public import CORALean.Global.StepOf

@[expose] public section

/-!
# A rational, rounded up into the scalar

`ratUp q`: `num` and `den` by binary doubling, `num` rounded up and `den` down, then `divUp`. Made
for a horizon `t_f - t_i` held exactly in ℚ that has to become a step.

The result is at least `q` (`le_ratUp`) where `q` is nonnegative and the denominator stays positive
after the rounding down; `ratUpHolds` tests both. A tuning loop that only wants a candidate needs
neither: it reads the step it chose back through `ToRat`. `ratDown q` is the same from below
(`ratDown_le`).

## Inputs
* `q` – rational

## Output
* a scalar from the numerator rounded up over the denominator rounded down
-/

-- Authors:       Claude Opus 5.5, Claude Opus 5.6
-- Written:       02-October-2026
-- Last update:   23-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- `[inf, sup]` around `k`, by binary doubling. -/
@[step_of ratUp]
def step_natBracket : ℕ → Interval 𝕋
  | 0 => ⟨zero, zero⟩
  | k + 1 =>
    let h := step_natBracket ((k + 1) / 2)                             -- ⌊(k + 1)/2⌋
    let d : Interval 𝕋 := ⟨addDown h.inf h.inf, addUp h.sup h.sup⟩   -- doubled
    if (k + 1) % 2 = 0 then d else ⟨addDown d.inf one, addUp d.sup one⟩ -- and one more if odd
termination_by k => k
decreasing_by omega


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `q`, rounded up for a positive `q`: the numerator up over the denominator down. -/
def ratUp (q : ℚ) : 𝕋 :=
  divUp (step_natBracket q.num.toNat).sup (step_natBracket q.den).inf

/-- `q`, rounded down for a nonnegative `q`: the numerator down over the denominator up. -/
def ratDown (q : ℚ) : 𝕋 :=
  divDown (step_natBracket q.num.toNat).inf (step_natBracket q.den).sup

/-- Whether `ratUp q` is certainly at least `q`: `q` is nonnegative, and the denominator is positive
after its rounding down. -/
def ratUpHolds (𝕋 : Type) [FloatOps 𝕋] (q : ℚ) : Bool :=
  0 ≤ q && ltStrict zero (step_natBracket (𝕋 := 𝕋) q.den).inf

variable [SoundFloatArithmetic 𝕋]

open SoundFloatArithmetic

/-- The bracket holds the natural number. -/
private theorem natBracket_holds (k : ℕ) : -- --- CONCL ---
    toReal (step_natBracket (𝕋 := 𝕋) k).inf ≤ k ∧
      (k : ℝ) ≤ toReal (step_natBracket (𝕋 := 𝕋) k).sup := by -- --- PROOF ---
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [step_natBracket, toReal_zero]
    | succ k =>
      -- the half, doubled
      obtain ⟨h1, h2⟩ := ih ((k + 1) / 2) (by omega)
      set h := step_natBracket (𝕋 := 𝕋) ((k + 1) / 2) with hh
      have h3 := addDown_le_add h.inf h.inf
      have h4 := add_le_addUp h.sup h.sup
      have h5 := addDown_le_add (addDown h.inf h.inf) one
      have h6 := add_le_addUp (addUp h.sup h.sup) one
      rw [toReal_one] at h5 h6
      rw [step_natBracket]
      split_ifs with hk
      · -- an even number is twice its half
        have he : ((k + 1 : ℕ) : ℝ) = 2 * ((k + 1) / 2 : ℕ) := by
          exact_mod_cast (show k + 1 = 2 * ((k + 1) / 2) by omega)
        rw [he]
        constructor <;> simp only [← hh] <;> linarith
      · -- an odd one is one more
        have ho : ((k + 1 : ℕ) : ℝ) = 2 * ((k + 1) / 2 : ℕ) + 1 := by
          exact_mod_cast (show k + 1 = 2 * ((k + 1) / 2) + 1 by omega)
        rw [ho]
        constructor <;> simp only [← hh] <;> linarith

/-- Where `ratUpHolds` says so, `ratUp q` is at least `q`. -/
theorem le_ratUp {q : ℚ} (h : ratUpHolds 𝕋 q = true) : -- --- CONCL ---
    (q : ℝ) ≤ toReal (ratUp (𝕋 := 𝕋) q) := by -- --- PROOF ---
  simp only [ratUpHolds, Bool.and_eq_true, decide_eq_true_eq] at h
  have hd := toReal_lt_of_ltStrict h.2
  rw [toReal_zero] at hd
  have hnum : ((q.num.toNat : ℕ) : ℝ) = q.num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr h.1)
  obtain ⟨-, hn⟩ := natBracket_holds (𝕋 := 𝕋) q.num.toNat
  obtain ⟨hdle, -⟩ := natBracket_holds (𝕋 := 𝕋) q.den
  refine le_trans ?_ (div_le_divUp _ _ hd)
  rw [Rat.cast_def, ← hnum]
  exact div_le_div₀ (le_trans (Nat.cast_nonneg _) hn) hn hd hdle

/-- `ratDown q` is at most a nonnegative `q`. -/
theorem ratDown_le {q : ℚ} (h : 0 ≤ q) : -- --- CONCL ---
    toReal (ratDown (𝕋 := 𝕋) q) ≤ (q : ℝ) := by -- --- PROOF ---
  have hden : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hnum : ((q.num.toNat : ℕ) : ℝ) = q.num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr h)
  obtain ⟨hn, -⟩ := natBracket_holds (𝕋 := 𝕋) q.num.toNat
  obtain ⟨-, hd⟩ := natBracket_holds (𝕋 := 𝕋) q.den
  have hd0 := lt_of_lt_of_le hden hd
  refine le_trans (divDown_le_div _ _ hd0) ?_
  rw [Rat.cast_def, ← hnum]
  exact le_trans (div_le_div_of_nonneg_right hn hd0.le)
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden hd)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
