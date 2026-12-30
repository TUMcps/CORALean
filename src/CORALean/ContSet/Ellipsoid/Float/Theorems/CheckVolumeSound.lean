module

public import CORALean.ContSet.Ellipsoid.Float.Operations.CheckVolume
public import CORALean.ContSet.Ellipsoid.Float.Theorems.HoldsOffsetSound
public import CORALean.ContSet.Ellipsoid.Real.Theorems.VolumeEq
public import CORALean.ContSet.Ellipsoid.Real.Theorems.OfShapeEq
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

@[expose] public section

/-!
# A volume that passes the check is the volume

## Inputs
* `tol` – tolerance
* `v` – the claimed value or witness
* `Q` – the shape matrix
* `c` – the center or constant

## Hypotheses
* `h` – the check passes

## Conclusion
* the Lebesgue volume of the ellipsoid is `V ≥ 0` with `(1 - tol) V² ≤ v² ≤ (1 + tol) V²`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix

variable {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

private theorem Ellipsoid.aux_ballSq (n : ℕ) : -- --- CONCL ---
    (Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2 + 1)) ^ 2 =
      (Ellipsoid.step_ballSq n : ℝ) * Real.pi ^ (2 * (n / 2)) := by -- --- PROOF ---
  have hπ := Real.pi_pos
  -- even and odd dimension
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · have e : ((2 * m : ℕ) : ℝ) / 2 = m := by push_cast; ring
    have h2 : 2 * m % 2 = 0 := by omega
    have h3 : 2 * m / 2 = m := by omega
    rw [e, Real.Gamma_nat_eq_factorial, Real.rpow_natCast, Ellipsoid.step_ballSq, if_pos h2, h3]
    push_cast
    rw [div_pow, ← pow_mul, mul_comm m 2]
    ring
  · have e : ((2 * m + 1 : ℕ) : ℝ) / 2 = m + 1 / 2 := by push_cast; ring
    have h2 : ¬(2 * m + 1) % 2 = 0 := by omega
    have h3 : (2 * m + 1) / 2 = m := by omega
    -- `Γ (k + 3/2)` by induction
    have hG : ∀ k : ℕ, Real.Gamma ((k : ℝ) + 1 / 2 + 1) =
        ((2 * k + 1).factorial : ℝ) * Real.sqrt Real.pi / (2 ^ (2 * k + 1) * k.factorial) := by
      intro k
      induction k with
      | zero =>
        rw [Nat.cast_zero, zero_add, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
        norm_num
        ring
      | succ k ih =>
        have : ((k + 1 : ℕ) : ℝ) + 1 / 2 + 1 = ((k : ℝ) + 1 / 2 + 1) + 1 := by push_cast; ring
        rw [this, Real.Gamma_add_one (by positivity), ih]
        -- the factorial two steps on
        have f1 : (2 * (k + 1) + 1).factorial =
            (2 * k + 3) * ((2 * k + 2) * (2 * k + 1).factorial) := by
          rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by ring, Nat.factorial_succ,
            Nat.factorial_succ]
        rw [f1, Nat.factorial_succ k, show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, pow_add]
        push_cast
        field_simp
        ring
    rw [e, hG, Real.rpow_add hπ, Real.rpow_natCast, ← Real.sqrt_eq_rpow, Ellipsoid.step_ballSq,
      if_neg h2, h3]
    have hs : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hπ).ne'
    push_cast
    rw [show (4 : ℝ) ^ (2 * m + 1) = (2 ^ (2 * m + 1)) ^ 2 by
      rw [← pow_mul, mul_comm _ 2, pow_mul]; norm_num]
    field_simp
    ring


-- =======================================  MAIN THEOREM  ======================================= --

theorem Ellipsoid.checkVolume_sound {tol v : ℚ} {Q : Matrix (Fin n) (Fin n) ℚ}
    (h : Ellipsoid.checkVolume tol Q v = true) (c : Fin n → ℝ) : -- --- CONCL ---
    ∃ V : ℝ, 0 ≤ V ∧
      MeasureTheory.volume (Real.Ellipsoid.ofShape (Q.map (Rat.cast : ℚ → ℝ)) c).toSet =
      ENNReal.ofReal V ∧ 0 ≤ (v : ℝ) ∧ (1 - tol) * V ^ 2 ≤ (v : ℝ) ^ 2 ∧
      (v : ℝ) ^ 2 ≤ (1 + tol) * V ^ 2 := by -- --- PROOF ---
  simp only [Ellipsoid.checkVolume, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hpsd, ⟨⟨⟨hv, ht0⟩, ht1⟩, hlo⟩, hhi⟩ := h
  -- the determinant, and the square of the volume
  have hQ := (Ellipsoid.holdsOffset_sound hpsd).1
  have hdet : (Q.map (Rat.cast : ℚ → ℝ)).det = (Q.det : ℝ) :=
    (RingHom.map_det (Rat.castHom ℝ) Q).symm
  have hd0 : (0 : ℝ) ≤ (Q.det : ℝ) := hdet ▸ hQ.det_nonneg
  set W : ℝ := Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2 + 1) with hW
  have hW0 : 0 ≤ W := by
    have := Real.Gamma_pos_of_pos (show (0 : ℝ) < (n : ℝ) / 2 + 1 by positivity)
    have := Real.pi_pos
    positivity
  have hV2 : (W * Real.sqrt (Q.det : ℝ)) ^ 2 =
      (Ellipsoid.step_ballSq n : ℝ) * (Q.det : ℝ) * Real.pi ^ (2 * (n / 2)) := by
    rw [mul_pow, Real.sq_sqrt hd0, hW, Ellipsoid.aux_ballSq]
    ring
  -- the rational factor is not negative
  have hb : (0 : ℝ) ≤ (Ellipsoid.step_ballSq n : ℝ) * (Q.det : ℝ) := by
    refine mul_nonneg ?_ hd0
    have : 0 ≤ Ellipsoid.step_ballSq n := by
      unfold Ellipsoid.step_ballSq
      split_ifs <;> positivity
    exact_mod_cast this
  -- `π` between its two decimals
  have pl : (314159265358979323846 / 10 ^ 20 : ℝ) < Real.pi := by
    refine lt_of_le_of_lt (le_of_eq ?_) Real.pi_gt_d20; norm_num
  have pu : Real.pi < (314159265358979323847 / 10 ^ 20 : ℝ) := by
    refine lt_of_lt_of_le Real.pi_lt_d20 (le_of_eq ?_); norm_num
  refine ⟨W * Real.sqrt (Q.det : ℝ), mul_nonneg hW0 (Real.sqrt_nonneg _), ?_,
    by exact_mod_cast hv, ?_, ?_⟩
  · rw [Real.Ellipsoid.volume_eq, Real.Ellipsoid.ofShape_eq hQ, Real.Ellipsoid.volume]
    simp only [hdet, ← hW]
  -- the lower bound
  · have h1 : (1 - (tol : ℝ)) * ((Ellipsoid.step_ballSq n : ℝ) * (Q.det : ℝ) *
        (314159265358979323847 / 10 ^ 20 : ℝ) ^ (2 * (n / 2))) ≤ (v : ℝ) ^ 2 := by
      have := (Rat.cast_le (K := ℝ)).mpr hlo
      push_cast at this ⊢
      linarith
    rw [hV2]
    refine le_trans ?_ h1
    have : (0 : ℝ) ≤ 1 - tol := by
      have : (tol : ℝ) < 1 := by exact_mod_cast ht1
      linarith
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ Real.pi_pos.le pu.le _) hb) this
  -- the upper bound
  · have h1 : (v : ℝ) ^ 2 ≤ (1 + (tol : ℝ)) * ((Ellipsoid.step_ballSq n : ℝ) * (Q.det : ℝ) *
        (314159265358979323846 / 10 ^ 20 : ℝ) ^ (2 * (n / 2))) := by
      have := (Rat.cast_le (K := ℝ)).mpr hhi
      push_cast at this ⊢
      linarith
    rw [hV2]
    refine le_trans h1 ?_
    have : (0 : ℝ) ≤ 1 + tol := by
      have : (0 : ℝ) ≤ tol := by exact_mod_cast ht0
      linarith
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) pl.le _) hb) this

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
