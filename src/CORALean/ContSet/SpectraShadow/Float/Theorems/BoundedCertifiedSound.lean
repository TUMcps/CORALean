module

public import CORALean.ContSet.SpectraShadow.Float.Operations.BoundedCertified
public import CORALean.ContSet.SpectraShadow.Float.Theorems.SupportCertifiedOuter
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

/-!
# A shadow that is found bounded is

## Inputs
* `S` – spectrahedral shadow
* `H` – the rows of its inequality
* `Y` – the dual matrices, for the axis `i` upward at `2i`, downward at `2i + 1`

## Hypotheses
* `h` – the answer is `true`

## Conclusion
* one number bounds every coordinate of every point
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   29-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem SpectraShadow.boundedCertified_sound {S : SpectraShadow 𝕋 (Vec 𝕋 n)} {H : HalfspaceRows 𝕋}
    {Y : ℕ → Option (Array (Array ℚ))} (h : S.boundedCertified H Y = true) : -- --- CONCL ---
    ∃ r : ℝ, ∀ x ∈ InflatedContSet.nominalSet S, ∀ i, |x i| ≤ r := by -- --- PROOF ---
  simp only [SpectraShadow.boundedCertified, List.all_eq_true, List.mem_finRange, true_implies,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  -- a bound of `s x i` for each axis and sign
  have key : ∀ (i : Fin n) (s : 𝕋) (Y : Option (Array (Array ℚ))),
      (match S.supportCertified H Y (Pi.single i s) with
      | .ok q => q.lower.isSome || q.empty
      | .error _ => false) = true →
      ∃ r : ℝ, ∀ x ∈ InflatedContSet.nominalSet S, toReal s * x i ≤ r := fun i s Y hs => by
    split at hs
    · rename_i q hq
      obtain ⟨hb, he⟩ := SpectraShadow.supportCertified_outer hq
      rw [Bool.or_eq_true] at hs
      rcases hs with hs | hs
      · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
        refine ⟨-toReal v, fun x hx => (hb v hv x hx).trans' (le_of_eq ?_)⟩
        rw [Finset.sum_eq_single i (fun k _ hk => by
          rw [Pi.single_eq_of_ne hk]
          exact (congrArg (· * x k) toReal_zero).trans (zero_mul _)) (by simp),
          Pi.single_eq_same]
      · exact ⟨0, fun x hx => by rw [he hs] at hx; exact hx.elim⟩
    · simp at hs
  choose u hu using fun i => key i one _ (h i).1
  choose l hl using fun i => key i (neg one) _ (h i).2
  -- the sum of the magnitudes is above each of them
  refine ⟨∑ i, (|u i| + |l i|), fun x hx i => ?_⟩
  have h1 := hu i x hx
  have h2 := hl i x hx
  rw [toReal_one, one_mul] at h1
  rw [toReal_neg, toReal_one] at h2
  have h3 : |u i| + |l i| ≤ ∑ i, (|u i| + |l i|) :=
    Finset.single_le_sum (f := fun i => |u i| + |l i|) (fun _ _ => by positivity)
      (Finset.mem_univ i)
  refine (abs_le.mpr ⟨?_, ?_⟩).trans h3
  · linarith [le_abs_self (l i), abs_nonneg (u i)]
  · linarith [le_abs_self (u i), abs_nonneg (l i)]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
