module

public import CORALean.ContSet.Ellipsoid.Float.Operations.PointsCertified
public import CORALean.ContSet.Ellipsoid.Real.Theorems.AddMulVecMemToSet

@[expose] public section

/-!
# The points given for an ellipsoid are near it

## Inputs
* `E` – the ellipsoid
* `tol` – the tolerance
* `P` – the points
* `W` – for each point the solution of the client

## Hypotheses
* `psd` – the shape matrix is positive semi-definite, as the constructor asks

## Conclusion
* for every point that is given, a point of the ellipsoid of `Q` and `q` that differs from it in no
  coordinate by more than the tolerance, or that share of the coordinate
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic Matrix

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Ellipsoid.pointsCertified_near {E : Ellipsoid 𝕋 n} {tol : 𝕋} {P W : Array (Vec 𝕋 n)}
    (psd : (toRealMat E.Q).PosSemidef) : -- --- CONCL ---
    ∀ S ∈ E.pointsCertified tol P W, ∀ p ∈ S,
      ∃ y ∈ (⟨toRealMat E.Q, toRealVec E.q, psd⟩ : Real.Ellipsoid n).toSet,
        ∀ i, |y i - toReal (p i)| ≤
          toReal tol * max 1 |toReal (p i)| := by -- --- PROOF ---
  intro S hS p hp
  simp only [Ellipsoid.pointsCertified, Option.mem_def, Option.ite_none_right_eq_some,
    Option.some.injEq, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    List.mem_finRange, forall_const] at hS
  obtain ⟨hall, rfl⟩ := hS
  obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hp
  obtain ⟨hw, hd⟩ := hall k hk
  set w := W.getD k fun _ => zero with hwdef
  -- `wᵀ Q w ≤ 1` over the reals
  have hq : toRealVec w ⬝ᵥ (toRealMat E.Q *ᵥ toRealVec w) ≤ 1 := by
    have := (Rat.cast_le (K := ℝ)).mpr hw
    push_cast at this
    simpa only [dotProduct, mulVec, toRealVec, toRealMat, Matrix.of_apply, ToRat.toReal_toRat]
      using this
  refine ⟨_, Real.Ellipsoid.add_mulVec_mem_toSet ⟨toRealMat E.Q, toRealVec E.q, psd⟩ hq,
    fun i => ?_⟩
  have := (Rat.cast_le (K := ℝ)).mpr (hd i)
  push_cast at this
  simpa only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk, Option.getD_some,
    Pi.add_apply, dotProduct, mulVec, toRealVec, toRealMat, Matrix.of_apply, ToRat.toReal_toRat]
    using this

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
