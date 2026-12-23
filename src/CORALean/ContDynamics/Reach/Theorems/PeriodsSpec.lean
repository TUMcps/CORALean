module

public import CORALean.ContDynamics.Reach.Operations.Periods

@[expose] public section

/-!
# What the step sizes of `Reach.periods` mean

The steps span the horizon exactly, period `i` starts at `i dt`, before the horizon, and lasts `dt`
or what is left.

## Inputs
* `dt` – control period
* `tFinal` – horizon
* `δ` – step sizes of a whole period
* `last` – step sizes of the rest of the horizon

## Hypotheses
* none

## Conclusion
* the period is positive, the step sizes sum to the horizon, and those of period `i` to its length
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- =======================================  MAIN THEOREM  ======================================= --

theorem Reach.periods_spec {dt tFinal : ℚ} {δ last : List 𝕋} : -- --- CONCL ---
    ∀ ps ∈ Reach.periods dt tFinal δ last,
      0 < dt ∧ ((ps.map fun p => (p.map ToRat.toRat).sum).sum = tFinal) ∧
        ∀ (i : ℕ) (hi : i < ps.length), (i : ℚ) * dt < tFinal ∧
          ((ps.take i).map fun p => (p.map ToRat.toRat).sum).sum = i * dt ∧
          (ps[i].map ToRat.toRat).sum = min dt (tFinal - i * dt) := by -- --- PROOF ---
  intro ps (h : Reach.periods dt tFinal δ last = some ps)
  simp only [Reach.periods] at h
  split_ifs at h with hc
  all_goals obtain ⟨hdt, hT, hδ, hlast⟩ := hc
  all_goals
    simp only [Option.some.injEq] at h
    subst h
    set H := ⌊tFinal / dt⌋₊
    -- the whole periods end before the horizon, which is less than one more away
    have hH : (H : ℚ) * dt ≤ tFinal := by
      have := Nat.floor_le (div_nonneg hT hdt.le)
      rwa [le_div_iff₀ hdt] at this
    have hH' : tFinal < (H : ℚ) * dt + dt := by
      have := Nat.lt_floor_add_one (tFinal / dt)
      rw [div_lt_iff₀ hdt] at this
      linarith
    refine ⟨hdt, ?_, fun i hi => ?_⟩
  -- 1. there is a rest
  · simp [hδ, hlast]
  · simp only [List.length_append, List.length_replicate, List.length_singleton] at hi
    have hiH : (i : ℚ) ≤ H := by exact_mod_cast (by omega : i ≤ H)
    have hle : (i : ℚ) * dt ≤ H * dt := mul_le_mul_of_nonneg_right hiH hdt.le
    refine ⟨by linarith, ?_, ?_⟩
    · rw [List.take_append_of_le_length (by simp; omega)]
      simp [List.take_replicate, hδ, min_eq_left (by omega : i ≤ H)]
    · rcases Nat.lt_or_ge i H with hlt | hge
      · have h1 : (i : ℚ) + 1 ≤ H := by exact_mod_cast hlt
        rw [List.getElem_append_left (by simpa using hlt), List.getElem_replicate, hδ,
          min_eq_left (by nlinarith)]
      · obtain rfl : i = H := by omega
        rw [List.getElem_append_right (by simp)]
        simp only [List.length_replicate, Nat.sub_self, List.getElem_cons_zero, hlast]
        rw [min_eq_right (by linarith)]
  -- 2. the horizon is a whole number of periods
  · have : tFinal = H * dt := by linarith
    simp [hδ, ← this]
  · simp only [List.append_nil, List.length_replicate] at hi
    have h1 : (i : ℚ) + 1 ≤ H := by exact_mod_cast hi
    refine ⟨by nlinarith, ?_, ?_⟩
    · simp [List.take_replicate, hδ, min_eq_left hi.le]
    · simp only [List.append_nil, List.getElem_replicate, hδ]
      rw [min_eq_left (by nlinarith)]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
