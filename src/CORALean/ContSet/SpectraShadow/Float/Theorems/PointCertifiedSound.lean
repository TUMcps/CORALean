module

public import CORALean.ContSet.SpectraShadow.Float.Operations.PointCertified
public import CORALean.ContSet.SpectraShadow.Float.Theorems.SupportCertifiedOuter
public import CORALean.ContSet.SpectraShadow.Float.Theorems.ContainsCertifiedNear

@[expose] public section

/-!
# A shadow that is found to be a point is one

## Inputs
* `S` – spectrahedral shadow
* `H` – the rows of its inequality
* `Y` – the dual matrices, for the axis `i` upward at `2i`, downward at `2i + 1`
* `hints` – variables of points
* `p` – the point
* `tol` – tolerance

## Hypotheses
* `h` – the answer is `true`

## Conclusion
* the shadow is not empty, and none of its points differs from `p` by more than the tolerance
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

theorem SpectraShadow.pointCertified_sound {S : SpectraShadow 𝕋 (Vec 𝕋 n)} {H : HalfspaceRows 𝕋}
    {Y : ℕ → Option (Array (Array ℚ))} {hints : List (Array 𝕋)} {p : Vec 𝕋 n} {tol : 𝕋}
    (h : S.pointCertified H Y hints p tol = true) : -- --- CONCL ---
    (InflatedContSet.nominalSet S).Nonempty ∧
      ∀ x ∈ InflatedContSet.nominalSet S,
        ∀ i, |x i - toReal (p i)| ≤ toReal tol := by -- --- PROOF ---
  simp only [SpectraShadow.pointCertified, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    true_implies, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  obtain ⟨hp, h⟩ := h
  obtain ⟨y, hy, -⟩ := SpectraShadow.containsCertified_near hp
  -- the bound along each axis and sign
  have key : ∀ (i : Fin n) (s : 𝕋) (Y : Option (Array (Array ℚ))),
      (match S.supportCertified H Y (Pi.single i s) with
      | .ok q => q.lower.any fun v =>
        (-ToRat.toRat v - ToRat.toRat s * ToRat.toRat (p i) ≤ ToRat.toRat tol : Bool)
      | .error _ => false) = true →
      ∀ x ∈ InflatedContSet.nominalSet S,
        toReal s * x i - toReal s * toReal (p i) ≤ toReal tol := fun i s Y hs x hx => by
    split at hs
    · rename_i q hq
      obtain ⟨v, hv, hle⟩ := (Option.any_eq_true _ _).mp hs
      have hle := of_decide_eq_true hle
      rw [← Rat.cast_le (K := ℝ)] at hle
      push_cast at hle
      simp only [ToRat.toReal_toRat] at hle
      -- the support function along the axis
      have hb := (SpectraShadow.supportCertified_outer hq).1 v hv x hx
      rw [Finset.sum_eq_single i (fun k _ hk => by
        rw [Pi.single_eq_of_ne hk]
        exact (congrArg (· * x k) toReal_zero).trans (zero_mul _)) (by simp),
        Pi.single_eq_same] at hb
      linarith
    · simp at hs
  refine ⟨⟨y, hy⟩, fun x hx i => ?_⟩
  have h1 := key i one _ (h i).1 x hx
  have h2 := key i (neg one) _ (h i).2 x hx
  rw [toReal_one] at h1
  rw [toReal_neg, toReal_one] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
