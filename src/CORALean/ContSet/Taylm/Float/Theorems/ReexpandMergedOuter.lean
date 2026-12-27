module

public import CORALean.ContSet.Taylm.Float.Operations.ReexpandMerged
public import CORALean.ContSet.Taylm.Float.Theorems.AccumTermsLe
public import CORALean.ContSet.Taylm.Float.Theorems.ReexpandOuter
public import CORALean.ContSet.Taylm.Real.Theorems.PolyOfCons
public import CORALean.ContSet.Taylm.Real.Theorems.PolyOfNil

@[expose] public section

/-!
# The merged re-expansion encloses the function on the sub-box

The merged terms are those of `Taylm.reexpand` up to the bound `accumTerms` returns, which the error
box takes in, and a dropped coefficient is zero.

## Inputs
* `T` – Taylor model
* `f` – enclosed function
* `m` – center of the sub-box
* `r` – radius of the sub-box

## Hypotheses
* `h` – the model encloses the function
* `hmr` – center plus radius stays within the unit interval

## Conclusion
* the result encloses the function on the sub-box, in the variables of the sub-box
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The dropped coefficients are zero, so the polynomial is that of all terms. -/
private theorem Taylm.aux_polyOf_dropZeros (L : List (𝕋 × (Fin n → ℕ)))
    (t : Vec ℝ n) : -- --- CONCL ---
    Real.Taylm.polyOf ((L.filter fun a => !(le a.1 zero && le zero a.1)).map
      fun a => (toReal a.1, a.2)) t = Real.Taylm.polyOf (L.map fun a => (toReal a.1, a.2)) t
    := by -- --- PROOF ---
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.filter_cons]
    split_ifs with h
    · simp only [List.map_cons, Real.Taylm.polyOf_cons, ih]
    · -- both comparisons hold
      have h0 : toReal a.1 = 0 := by
        simp only [Bool.not_eq_true, Bool.not_eq_false', Bool.and_eq_true] at h
        have h₁ := toReal_le_of_le h.1
        have h₂ := toReal_le_of_le h.2
        rw [toReal_zero] at h₁ h₂
        linarith
      simp only [List.map_cons, Real.Taylm.polyOf_cons, ih, h0, zero_mul, zero_add]


-- =======================================  MAIN THEOREM  ======================================= --

theorem Taylm.reexpandMerged_outer {T : Taylm 𝕋 n} {f : Vec ℝ n → ℝ} (h : T.Encloses f)
    (m r : Vec 𝕋 n) (hmr : ∀ k, |toReal (m k)| + |toReal (r k)| ≤ 1) : -- --- CONCL ---
    (T.reexpandMerged m r).Encloses
      fun s => f fun k => toReal (m k) + toReal (r k) * s k := by -- --- PROOF ---
  intro s hs
  have hE := Taylm.reexpand_outer h m r hmr s hs
  -- the merged terms against all of them
  have hK := abs_le.1 (Taylm.accumTerms_le [] (T.reexpand m r).terms hs)
  have h₁ := subDown_le_sub (T.reexpand m r).I_error.inf
    (Taylm.accumTerms [] (T.reexpand m r).terms).2
  have h₂ := add_le_addUp (T.reexpand m r).I_error.sup
    (Taylm.accumTerms [] (T.reexpand m r).terms).2
  simp only [Taylm.reexpandMerged, Taylm.inflated, Real.Taylm.poly, Taylm.aux_polyOf_dropZeros,
    List.map_nil, Real.Taylm.polyOf_nil] at *
  constructor <;> linarith [hE.1, hE.2, hK.1, hK.2]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
