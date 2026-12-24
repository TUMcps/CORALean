module

public import CORALean.ContSet.Interval.Float.Instances
public import CORALean.ContSet.Taylm.Float.Operations.Affine
public import CORALean.ContSet.Taylm.Real.Theorems.Basic
public import CORALean.ContSet.Taylm.Real.Theorems.MonomialSingle
public import CORALean.ContSet.Taylm.Real.Theorems.PolyOfAppend
public import CORALean.ContSet.Taylm.Real.Theorems.PolyOfCons
public import CORALean.ContSet.Taylm.Real.Theorems.PolyOfNil

@[expose] public section

/-!
# The affine models of a box hold it

Every point of the box is the value of the models at the variables `(x - mid) / rad`, which lie
in `[-1, 1]` since the radius is the larger distance of the ends from the center.

## Inputs
* `I` – bounded box

## Hypotheses
* none

## Conclusion
* the box is contained in the set of its affine models
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A term that the test of its coefficient leaves out is zero. -/
private theorem aux_polyOf_term (c : 𝕋) (e : Fin n → ℕ) (t : Vec ℝ n) : -- --- CONCL ---
    Real.Taylm.polyOf ((if le c zero && le zero c then [] else [(c, e)]).map
      fun a => (toReal a.1, a.2)) t = toReal c * Real.Taylm.monomial e t := by -- --- PROOF ---
  split_ifs with h
  · rw [Bool.and_eq_true] at h
    have h1 := toReal_le_of_le h.1
    have h2 := toReal_le_of_le h.2
    rw [toReal_zero] at h1 h2
    rw [le_antisymm h1 h2, zero_mul]
    exact Real.Taylm.polyOf_nil t
  · simp [Real.Taylm.polyOf_cons, Real.Taylm.polyOf_nil]


-- =======================================  MAIN THEOREM  ======================================= --

theorem Taylm.affine_contains (I : Interval (Vec 𝕋 n)) : -- --- CONCL ---
    I.toSet ⊆ Taylm.toSet (Taylm.affine I) := by -- --- PROOF ---
  intro x hx
  let mid : Fin n → 𝕋 := fun i => half (addUp (I.inf i) (I.sup i))
  let rad : Fin n → 𝕋 := fun i => maximum (subUp (I.sup i) (mid i)) (subUp (mid i) (I.inf i))
  -- the point is no further from the center than the radius
  have hr : ∀ i, |x i - toReal (mid i)| ≤ toReal (rad i) := by
    intro i
    obtain ⟨h1, h2⟩ : toReal (I.inf i) ≤ x i ∧ x i ≤ toReal (I.sup i) := hx i
    have h3 := sub_le_subUp (I.sup i) (mid i)
    have h4 := sub_le_subUp (mid i) (I.inf i)
    simp only [rad, toReal_maximum]
    rw [abs_le]
    constructor
    · linarith [le_max_right (toReal (subUp (I.sup i) (mid i))) (toReal (subUp (mid i) (I.inf i)))]
    · linarith [le_max_left (toReal (subUp (I.sup i) (mid i))) (toReal (subUp (mid i) (I.inf i)))]
  refine ⟨fun i => (x i - toReal (mid i)) / toReal (rad i), fun i => ?_, fun i => ?_⟩
  · -- the variables lie in `[-1, 1]`
    have h := div_le_one_of_le₀ (hr i) ((abs_nonneg _).trans (hr i))
    rw [← abs_of_nonneg ((abs_nonneg _).trans (hr i)), ← abs_div] at h
    exact h
  · -- the model is the point there
    have hp : (Taylm.affine I i).inflated.poly
        (fun i => (x i - toReal (mid i)) / toReal (rad i)) = x i := by
      show Real.Taylm.polyOf (List.map _ (_ ++ _)) _ = _
      rw [List.map_append, Real.Taylm.polyOf_append, aux_polyOf_term, aux_polyOf_term,
        Real.Taylm.monomial_zero, Real.Taylm.monomial_single]
      show toReal (mid i) * 1 + toReal (rad i) * ((x i - toReal (mid i)) / toReal (rad i)) = x i
      rcases eq_or_ne (toReal (rad i)) 0 with h0 | h0
      · have h := hr i
        rw [h0] at h
        have := abs_nonpos_iff.mp h
        rw [h0]; linarith
      · field_simp; ring
    show toReal zero + toReal zero ≤ x i - _ ∧ x i - _ ≤ toReal zero + toReal zero
    rw [hp, toReal_zero]
    constructor <;> linarith

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
