module

public import CORALean.ContSet.Taylm.Float.Operations.RangePow
public import CORALean.ContSet.Taylm.Float.Theorems.RangeMulMem

@[expose] public section

/-!
# The range of a power by repeated squaring holds the powers

CORA.cpp's `power_by_squares` at an exponent from 0 on. An odd power grows with its argument; an
even one is smallest at the end nearest to 0, or 0 where the interval may hold it.

## Inputs
* `a` – the interval
* `x` – a point of it
* `j` – the exponent

## Hypotheses
* `hx` – `x` lies in `a`

## Conclusion
* `x ^ j` lies in the range
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A number lies in the range with equal ends. -/
private theorem Taylm.aux_const (c : 𝕋) : Taylm.IsInRange ⟨c, c⟩ (toReal c) := ⟨le_rfl, le_rfl⟩

/-- What the passes of the squaring return. -/
private theorem Taylm.aux_powSquare : -- --- CONCL ---
    ∀ (fuel j : ℕ) (r : Option (Interval 𝕋)) (b : Interval 𝕋)
    (y x : ℝ), j ≤ fuel → (∀ R ∈ r, Taylm.IsInRange R y) → (r = none → y = 1) → Taylm.IsInRange b
        x →
    (1 ≤ j ∨ r ≠ none) → ∃ R
      ∈ Taylm.step_powSquare fuel r b j, Taylm.IsInRange R (y * x ^ j) := by -- --- PROOF ---
  intro fuel
  induction fuel with
  | zero =>
    intro j r b y x hj hr hn hb hne
    obtain rfl : j = 0 := by omega
    obtain ⟨R, hR⟩ := Option.ne_none_iff_exists'.mp (hne.resolve_left (by omega))
    exact ⟨R, hR, by simpa using hr R hR⟩
  | succ fuel ih =>
    intro j r b y x hj hr hn hb hne
    rw [Taylm.step_powSquare]
    -- no bit is left
    by_cases h0 : j = 0
    · subst h0
      rw [if_pos rfl]
      obtain ⟨R, hR⟩ := Option.ne_none_iff_exists'.mp (hne.resolve_left (by omega))
      exact ⟨R, hR, by simpa using hr R hR⟩
    rw [if_neg h0]
    have hb' : Taylm.IsInRange (if 1 < j then Taylm.rangeMul b b else b)
        (if 1 < j then x * x else x) := by
      split_ifs
      · exact Taylm.rangeMul_mem hb hb
      · exact hb
    -- the result takes the base at a set bit
    by_cases ho : j % 2 = 1
    · obtain ⟨R, hR, h⟩ := ih (j / 2) (some ((r.map fun r => Taylm.rangeMul r b).getD b))
        (if 1 < j then Taylm.rangeMul b b else b) (y * x) (if 1 < j then x * x else x)
        (by omega) (fun R hR => by
          obtain rfl := Option.some.inj hR
          cases r with
          | none => simpa [hn rfl] using hb
          | some R => simpa using Taylm.rangeMul_mem (hr R rfl) hb) (by simp) hb'
              (Or.inr (by simp))
      refine ⟨R, by simpa only [ho, if_true] using hR, ?_⟩
      convert h using 1
      split_ifs with hj1
      · rw [← sq, ← pow_mul, mul_assoc, ← pow_succ']; congr 2; omega
      · have : j = 1 := by omega
        subst this; simp
    -- an even count leaves the result
    · have hj2 : 1 < j := by omega
      obtain ⟨R, hR, h⟩ := ih (j / 2) r (if 1 < j then Taylm.rangeMul b b else b) y
        (if 1 < j then x * x else x) (by omega) hr hn hb' (Or.inl (by omega))
      refine ⟨R, by simpa only [ho, if_false] using hR, ?_⟩
      convert h using 1
      rw [if_pos hj2, ← sq, ← pow_mul]; congr 2; omega


-- =======================================  MAIN THEOREM  ======================================= --

theorem Taylm.rangePow_mem {a : Interval 𝕋} {x : ℝ} (hx : Taylm.IsInRange a x)
    (j : ℕ) : -- --- CONCL ---
    Taylm.IsInRange (Taylm.rangePow a j) (x ^ j) := by -- --- PROOF ---
  unfold Taylm.rangePow
  by_cases h0 : j = 0
  · subst h0; simp [Taylm.IsInRange, toReal_one]
  have H : ∀ c : 𝕋, Taylm.IsInRange ((Taylm.step_powSquare j none ⟨c, c⟩ j).getD ⟨one, one⟩)
      (toReal c ^ j) := fun c => by
    obtain ⟨R, hR, h⟩ := Taylm.aux_powSquare j j none ⟨c, c⟩ 1 (toReal c) le_rfl (by simp)
      (fun _ => rfl) (Taylm.aux_const c) (Or.inl (by omega))
    rw [Option.mem_def] at hR
    simpa [hR] using h
  have l := H a.inf
  have u := H a.sup
  simp only [if_neg h0]
  split_ifs with ho hz
  · have hodd : Odd j := Nat.odd_iff.mpr ho
    exact ⟨l.1.trans (hodd.pow_le_pow.mpr hx.1), (hodd.pow_le_pow.mpr hx.2).trans u.2⟩
  all_goals
    have he : Even j := Nat.even_iff.mpr (by omega)
    have hab : ∀ z : ℝ, z ^ j = |z| ^ j := fun z => by
      rw [← abs_pow, abs_of_nonneg (he.pow_nonneg z)]
    refine ⟨?_, ?_⟩
  · -- one side of `0`
    simp only [toReal_minimum]
    rcases (Bool.or_eq_true _ _).mp hz with h | h <;> have h := toReal_le_of_le h <;>
      rw [toReal_zero] at h
    · exact min_le_of_left_le (l.1.trans (pow_le_pow_left₀ h hx.1 j))
    · refine min_le_of_right_le (u.1.trans ?_)
      rw [hab, hab x]
      exact pow_le_pow_left₀ (abs_nonneg _) (by
        rw [abs_of_nonpos h, abs_of_nonpos (hx.2.trans h)]; linarith [hx.2]) j
  rotate_left
  · rw [toReal_zero]; exact he.pow_nonneg x
  all_goals
    -- the larger end above, on the side of `x`
    simp only [toReal_maximum]
    rcases le_total 0 x with h | h
    · exact le_max_of_le_right (le_trans (pow_le_pow_left₀ h hx.2 j) u.2)
    · refine le_max_of_le_left (le_trans ?_ l.2)
      rw [hab, hab (toReal a.inf)]
      exact pow_le_pow_left₀ (abs_nonneg _) (by
        rw [abs_of_nonpos h, abs_of_nonpos (hx.1.trans h)]; linarith [hx.1]) j

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
