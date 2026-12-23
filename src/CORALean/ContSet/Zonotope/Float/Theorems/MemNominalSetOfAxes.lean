module

public import CORALean.ContSet.Zonotope.Float.Theorems.MemNominalSet
public import Mathlib.Data.Sign.Basic

@[expose] public section

/-!
# A zonotope with its generators along the axes holds its box

If every generator has at most one nonzero entry, a point whose distance to the center is in every
row at most the row's radius is the center plus, per row, a factor in `[-1, 1]` times the radius.
The factor of a generator is that of its row, with the sign of its entry.

## Inputs
* `Z` – float zonotope
* `p` – point of the box

## Hypotheses
* `hax` – generators have one nonzero entry at most
* `hp` – distance to the center is at most the radius

## Conclusion
* the point lies in the nominal set
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic InflatedContSet

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A number at most the sum of absolute values is that sum with factors in `[-1, 1]`. -/
private theorem aux_factor {t R : ℝ} (h : |t| ≤ R) : -- --- CONCL ---
    ∃ θ : ℝ, |θ| ≤ 1 ∧ θ * R = t := by -- --- PROOF ---
  rcases (abs_nonneg t).trans h |>.eq_or_lt with h0 | h0
  · refine ⟨0, by simp, ?_⟩
    rw [← h0] at h
    simp [abs_nonpos_iff.mp h]
  · refine ⟨t / R, ?_, div_mul_cancel₀ _ h0.ne'⟩
    rw [abs_div, abs_of_pos h0]
    exact (div_le_one h0).mpr h


-- =======================================  MAIN THEOREM  ======================================= --

theorem Zonotope.mem_nominalSet_of_axes {Z : Zonotope (Vec 𝕋 n)} {p : Vec ℝ n}
    (hax : ∀ k i j, i ≠ j → toReal (Z.G k i) ≠ 0 → toReal (Z.G k j) = 0)
    (hp : ∀ i, |p i - toReal (Z.c i)| ≤ ∑ k, |toReal (Z.G k i)|) : -- --- CONCL ---
    p ∈ nominalSet Z := by -- --- PROOF ---
  have hθ : ∀ i, ∃ θ : ℝ, |θ| ≤ 1 ∧ θ * ∑ k, |toReal (Z.G k i)| = p i - toReal (Z.c i) :=
    fun i => aux_factor (hp i)
  choose θ hθ1 hθ using hθ
  -- the factor of a generator is that of its row, with the sign of its entry
  classical
  -- the axis of a generator, if it has one
  let ax : Fin Z.h → Option (Fin n) := fun k =>
    if h : ∃ i, toReal (Z.G k i) ≠ 0 then some h.choose else none
  let γ : Fin Z.h → ℝ := fun k => match ax k with
    | none => 0
    | some i => θ i * (SignType.sign (toReal (Z.G k i)) : ℝ)
  have hγ1 : ∀ k, |γ k| ≤ 1 := by
    intro k
    simp only [γ]
    cases ax k with
    | none => simp
    | some i =>
      rw [abs_mul]
      refine mul_le_one₀ (hθ1 i) (abs_nonneg _) ?_
      cases SignType.sign (toReal (Z.G k i)) <;> simp
  have hγ : ∀ k i, toReal (Z.G k i) * γ k = θ i * |toReal (Z.G k i)| := by
    intro k i
    by_cases h0 : toReal (Z.G k i) = 0
    -- an entry of zero gives nothing, another one is on the generator's axis
    · simp [h0]
    have hex : ∃ i, toReal (Z.G k i) ≠ 0 := ⟨i, h0⟩
    have hi : hex.choose = i := by
      by_contra hne
      exact h0 (hax k _ i hne hex.choose_spec)
    have : γ k = θ i * (SignType.sign (toReal (Z.G k i)) : ℝ) := by
      simp only [γ, ax, dif_pos hex, hi]
    rw [this, ← mul_assoc, mul_comm (toReal _) (θ i), mul_assoc, self_mul_sign]
  refine Zonotope.mem_nominalSet_iff.mpr ⟨γ, hγ1, fun i => ?_⟩
  simp only [hγ, ← Finset.mul_sum, hθ i]
  ring

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
