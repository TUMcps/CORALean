module

public import CORALean.ContSet.Zonotope.Float.Operations.MoveCenter
public import CORALean.ContSet.Zonotope.Float.Theorems.Basic

@[expose] public section

/-!
# The moved center loses no input

A point `a` of the set with the constant input `u` is a point of the moved set with the moved
constant input.

## Inputs
* `Z` – the set
* `u` – constant input, `none` for zero
* `a` – point of the set

## Hypotheses
* `ha` – `a` lies in the set

## Conclusion
* what `a + u` leaves of the moved constant input lies in the moved set
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Zonotope.moveCenter_outer (Z : Zonotope (Vec 𝕋 n)) (u : Option (Vec 𝕋 n)) {a : Vec ℝ n}
    (ha : a ∈ Z.toSet) : -- --- CONCL ---
    a + u.elim 0 toRealVec - (Z.moveCenter u).2.elim 0 toRealVec
      ∈ (Z.moveCenter u).1.toSet := by -- --- PROOF ---
  rw [moveCenter]
  split_ifs with h
  · simpa using ha
  · obtain ⟨y, ⟨β, hβ, rfl⟩, e, he, rfl⟩ := ha
    have hu : ∀ i, u.elim (0 : Vec ℝ n) toRealVec i = toReal (u.getD (fun _ => zero) i) := by
      intro i
      cases u with
      | none => exact toReal_zero.symm
      | some u => rfl
    set u' := u.getD fun _ => zero
    set v := Vector.ofFn fun i => addUp (u' i) (Z.c i)
    -- the same factors, and the error of the point plus what the rounding left
    refine ⟨∑ j, β j • (InflatedContSet.nominal Z : Real.Zonotope (Vec ℝ n)).G j, ⟨β, hβ, ?_⟩,
      fun i => e i + (toReal (u' i) + toReal (Z.c i) - toReal (v.get i)), fun i => ?_, ?_⟩
    · have h0 : (InflatedContSet.nominal { Z with
          c := fun _ => zero
          I_error := ⟨fun i => addDown (Z.I_error.inf i) (subDown (addDown (u' i) (Z.c i))
              (v.get i)),
            fun i => addUp (Z.I_error.sup i) (subUp (addUp (u' i) (Z.c i)) (v.get i))⟩ } :
          Real.Zonotope (Vec ℝ n)).c = 0 := funext fun _ => toReal_zero
      dsimp only
      rw [h0]
      exact (zero_add _).symm
    -- the error lies in the wider box
    · have h1 := addDown_le_add (Z.I_error.inf i) (subDown (addDown (u' i) (Z.c i)) (v.get i))
      have h2 := subDown_le_sub (addDown (u' i) (Z.c i)) (v.get i)
      have h3 := addDown_le_add (u' i) (Z.c i)
      have h4 := add_le_addUp (Z.I_error.sup i) (subUp (addUp (u' i) (Z.c i)) (v.get i))
      have h5 := sub_le_subUp (addUp (u' i) (Z.c i)) (v.get i)
      have h6 := add_le_addUp (u' i) (Z.c i)
      have h7 : toReal (Z.I_error.inf i) ≤ e i ∧ e i ≤ toReal (Z.I_error.sup i) := he i
      show toReal (addDown (Z.I_error.inf i) (subDown (addDown (u' i) (Z.c i)) (v.get i))) ≤
          e i + (toReal (u' i) + toReal (Z.c i) - toReal (v.get i)) ∧
        e i + (toReal (u' i) + toReal (Z.c i) - toReal (v.get i)) ≤
          toReal (addUp (Z.I_error.sup i) (subUp (addUp (u' i) (Z.c i)) (v.get i)))
      exact ⟨by linarith [h7.1], by linarith [h7.2]⟩
    · funext i
      show (∑ j, β j • (InflatedContSet.nominal Z : Real.Zonotope (Vec ℝ n)).G j) i +
          (e i + (toReal (u' i) + toReal (Z.c i) - toReal (v.get i))) =
        toReal (Z.c i) + (∑ j, β j • (InflatedContSet.nominal Z : Real.Zonotope (Vec ℝ n)).G j) i +
          e i + u.elim (0 : Vec ℝ n) toRealVec i - toReal (v.get i)
      rw [hu]
      ring

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
