module

public import CORALean.ContSet.SpectraShadow.Float.Operations.DualCertificate
public import CORALean.ContSet.SpectraShadow.Float.Theorems.MemNominalSet
public import CORALean.ContSet.SpectraShadow.Real.Theorems.TraceMulNonneg
public import CORALean.Global.LinProg.Certify.Theorems.NegativeDirectionEqNone
public import CORALean.Global.LinProg.Certify.Theorems.RatBelowLe

@[expose] public section

/-!
# A dual matrix bounds a shadow

Weak duality: for `Y ⪰ 0` and variables `β` that solve the inequality,
`0 ≤ ⟨A₀ + ∑ βₗ Aₗ, Y⟩ = ⟨A₀, Y⟩ - dᵀGβ`. Nothing is asked of the shadow: it may be unbounded,
flat or empty.

## Inputs
* `S` – spectrahedral shadow
* `Y` – the dual matrix, row by row
* `d` – direction

## Hypotheses
* none

## Conclusion
* the negated lower bound is at least `dᵀx` on the shadow, and a shadow that is found empty is
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A certified matrix as reals: positive semi-definite. -/
private theorem SpectraShadow.aux_psd {k : ℕ} {M : Matrix (Fin k) (Fin k) ℚ}
    (hs : ∀ i j, M i j = M j i) (h : negativeDirection M = none) : -- --- CONCL ---
    (M.map (fun q : ℚ => (q : ℝ))).PosSemidef := by -- --- PROOF ---
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j
    simp [Matrix.conjTranspose_apply, hs i j]
  · refine (negativeDirection_eq_none hs h x).trans_eq ?_
    simp [dotProduct, mulVec, Finset.mul_sum, mul_assoc]

/-- Weak duality: the pairing of `Y` with the inequality at its variables. -/
private theorem SpectraShadow.aux_dual {S : SpectraShadow 𝕋 (Vec 𝕋 n)}
    {M : Matrix (Fin S.k) (Fin S.k) ℚ} (hs : ∀ i j, M i j = M j i)
    (h : negativeDirection M = none) {β : Fin S.m → ℝ}
    (hβ : (toRealMat S.A₀ + ∑ l, β l • toRealMat (S.A l)).PosSemidef) : -- --- CONCL ---
    0 ≤ (step_inner S.A₀ M : ℝ) + ∑ l, β l * (step_inner (S.A l) M : ℝ) := by -- --- PROOF ---
  have h0 := CORALean.Real.SpectraShadow.trace_mul_nonneg hβ (aux_psd hs h)
  have he : ∀ A : Mat 𝕋 S.k S.k, (toRealMat A * M.map (fun q : ℚ => (q : ℝ))).trace =
      (step_inner A M : ℝ) := fun A => by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, step_inner, Matrix.map_apply, toRealMat]
    push_cast
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [ToRat.toReal_toRat, hs j i]
  rw [Matrix.add_mul, Matrix.trace_add, Matrix.sum_mul, Matrix.trace_sum] at h0
  simpa only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, he] using h0


-- =======================================  MAIN THEOREM  ======================================= --

theorem SpectraShadow.dualCertificate_outer (S : SpectraShadow 𝕋 (Vec 𝕋 n)) (Y : Array (Array ℚ))
    (d : Vec 𝕋 n) : -- --- CONCL ---
    (∀ v, (S.dualCertificate Y d).lower = some v → ∀ x ∈ InflatedContSet.nominalSet S,
      ∑ i, toReal (d i) * x i ≤ -toReal v) ∧
      ((S.dualCertificate Y d).empty = true →
        InflatedContSet.nominalSet S = ∅) := by -- --- PROOF ---
  constructor
  · intro v hv x hx
    simp only [dualCertificate] at hv
    split_ifs at hv with hb
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none, List.all_eq_true,
      List.mem_finRange, true_implies] at hb
    obtain ⟨⟨hs, hn⟩, he⟩ := hb
    obtain ⟨β, hβ, hxβ⟩ := SpectraShadow.mem_nominalSet_iff.mp hx
    have h0 := aux_dual hs hn hβ
    have h1 := LinProg.ratBelow_le _ hv
    simp only [he] at h0
    push_cast at h0 h1
    simp only [ToRat.toReal_toRat] at h0 h1
    -- the point along the direction
    have hsum : ∑ i, toReal (d i) * x i = ∑ i, toReal (d i) * toReal (S.c i) +
        ∑ l, β l * ∑ i, toReal (d i) * toReal (S.G l i) := by
      simp only [hxβ, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      rw [Finset.sum_comm]
      congr 1
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring
    rw [hsum]
    simp only [mul_neg, Finset.sum_neg_distrib] at h0
    linarith
  -- no variables pair with a negative value
  · intro he
    simp only [dualCertificate, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none,
      List.all_eq_true, List.mem_finRange, true_implies] at he
    obtain ⟨⟨⟨hs, hn⟩, hv⟩, hz⟩ := he
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨β, hβ, -⟩ := SpectraShadow.mem_nominalSet_iff.mp hx
    have h0 := aux_dual hs hn hβ
    simp only [hz, Rat.cast_zero, mul_zero, Finset.sum_const_zero, add_zero] at h0
    exact absurd h0 (not_le.mpr (by exact_mod_cast hv))

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
