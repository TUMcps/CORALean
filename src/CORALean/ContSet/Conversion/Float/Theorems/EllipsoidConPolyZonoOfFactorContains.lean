module

public import CORALean.ContSet.ConPolyZono.Real.Theorems.RelaxZero
public import CORALean.ContSet.ConPolyZono.Float.Theorems.MemNominalSet
public import CORALean.ContSet.Conversion.Float.Operations.Ellipsoid_to_ConPolyZono
public import CORALean.ContSet.Conversion.Real.Theorems.EllipsoidConPolyZonoOfFactorToSet

@[expose] public section

/-!
# The conversion with a factor `G` holds the set `{q + G u | ‖u‖₂ ≤ 1}`

The stored fields are the exact layer's conversion of `G` and nothing rounds.

## Inputs
* `G` – factor
* `q` – center
* `I` – error box
* `x` – point

## Hypotheses
* `hx` – `x = q + G u` with `‖u‖₂ ≤ 1`

## Conclusion
* every `q + G u` with `‖u‖₂ ≤ 1` is in the nominal set
-/

-- Authors:       Claude Opus 5.5, Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix FloatOps SoundFloatArithmetic InflatedContSet

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The stored fields read as the exact layer's conversion of the factor. -/
private theorem Ellipsoid.aux_nominal_conPolyZonoOfFactor (G : Mat 𝕋 n n) (q : Vec 𝕋 n)
    (I : Interval (Vec 𝕋 n)) : -- --- CONCL ---
    (Ellipsoid.conPolyZonoOfFactor G q I).nominalCore
      = Real.Ellipsoid.conPolyZonoOfFactor (toRealMat G) (toRealVec q) := by -- --- PROOF ---
  have hhalf : toReal (half (one : 𝕋)) = 1 / 2 := by rw [toReal_half, toReal_one]
  -- the fields agree entrywise
  show Real.ConPolyZono.mk _ _ _ _ _ _ _ (Real.PolyLevelSet.mk _ _ _ _ _ _ _) _ _ = _
  simp only [Real.Ellipsoid.conPolyZonoOfFactor]
  congr 1
  case e_GI => funext l i; exact l.elim0
  case e_cons =>
    congr 1
    case e_A =>
      funext i j
      change toReal (if j.val < n then (one : 𝕋) else neg (half one))
        = if j.val < n then (1 : ℝ) else -(1 / 2)
      split_ifs
      · exact toReal_one
      · rw [toReal_neg, hhalf]
    case e_b => funext i; exact hhalf
    case e_dom => exact Interval.nominal_unit _


-- =======================================  MAIN THEOREM  ======================================= --

theorem Ellipsoid.conPolyZonoOfFactor_contains (G : Mat 𝕋 n n) (q : Vec 𝕋 n)
    (I : Interval (Vec 𝕋 n)) {x : Vec ℝ n}
    (hx : ∃ u : Vec ℝ n, ‖u‖₂ ≤ 1 ∧ x = toRealVec q + toRealMat G *ᵥ u) : -- --- CONCL ---
    x ∈ nominalSet (Ellipsoid.conPolyZonoOfFactor G q I) := by -- --- PROOF ---
  -- the rows record no slack, so the nominal set is the stored fields' own
  have hs : toRealVec (Ellipsoid.conPolyZonoOfFactor G q I).cons.b_error = 0 :=
    funext fun _ => toReal_zero
  show x ∈ ((Ellipsoid.conPolyZonoOfFactor G q I).nominalCore.relax
    (toRealVec (Ellipsoid.conPolyZonoOfFactor G q I).cons.b_error)).toSet
  rw [hs, Real.ConPolyZono.relax_zero_toSet, Ellipsoid.aux_nominal_conPolyZonoOfFactor,
    ← Real.Ellipsoid.conPolyZonoOfFactor_toSet]
  exact hx

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
