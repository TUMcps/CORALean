module

public import CORALean.ContSet.InflatedContSet.Theorems.IsCompact
public import CORALean.ContSet.InflatedContSet.Theorems.MonoSubset
public import CORALean.ContSet.Interval.Float.Theorems.Basic
public import CORALean.ContSet.PolyZonotope.Float.Operations.Compact
public import CORALean.ContSet.PolyZonotope.Float.Operations.Construct
public import CORALean.ContSet.PolyZonotope.Float.Operations.Pick
public import CORALean.ContSet.PolyZonotope.Float.Operations.AbsorbRounding
public import CORALean.ContSet.PolyZonotope.Float.Operations.LinComb
public import CORALean.ContSet.PolyZonotope.Float.Operations.Materialise
public import CORALean.ContSet.PolyZonotope.Float.Operations.Mtimes
public import CORALean.ContSet.PolyZonotope.Float.Operations.Plus
public import CORALean.ContSet.PolyZonotope.Float.Operations.QuadMap
public import CORALean.ContSet.PolyZonotope.Float.Operations.ReduceAdaptive
public import CORALean.ContSet.PolyZonotope.Float.Operations.RepTab
public import CORALean.ContSet.PolyZonotope.Float.Operations.Restructure
public import CORALean.ContSet.PolyZonotope.Float.PolyZonotope
public import CORALean.ContSet.PolyZonotope.Float.Theorems.CompactFactorsNominal
public import CORALean.ContSet.PolyZonotope.Float.Theorems.CompactGensOuter
public import CORALean.ContSet.PolyZonotope.Float.Theorems.AbsorbRoundingOuter
public import CORALean.ContSet.PolyZonotope.Float.Theorems.ReduceByOuter
public import CORALean.ContSet.PolyZonotope.Real.Instances
public import CORALean.ContSet.PolyZonotope.Real.Operations.QuadMapE

@[expose] public section

/-!
# `ContSet/PolyZonotope/Float/Theorems`: small declarations

One section per declaration, at most five code lines each; alphabetical, after the
sections each one uses (CONTRIBUTING, "Small declarations").
-/


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

section

open FloatOps SoundFloatArithmetic InflatedContSet

variable {p h : ℕ} {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- =============================  `PolyZonotope.absorbRounding_q`  ============================== --
-- Authors:       Claude Opus 5
-- Written:       02-September-2026
-- Last update:   05-September-2026
-- Reviewed:      ---

omit [SoundFloatArithmetic 𝕋] in
/-- Every one of them was made dependent. -/
@[simp] theorem PolyZonotope.absorbRounding_q (pZ : PolyZonotope (Vec 𝕋 n)) :
    pZ.absorbRounding.q = 0 := rfl


-- ===========================  `PolyZonotope.compactFactors_outer`  ============================ --
-- Authors:       Claude Opus 5
-- Written:       02-September-2026
-- Last update:   05-September-2026
-- Reviewed:      ---

/-- Costs nothing at all: `compactFactors_nominal` already is the exact equality. -/
theorem PolyZonotope.compactFactors_outer (pZ : PolyZonotope (Vec 𝕋 n)) :
    pZ.toSet ⊆ pZ.compactFactors.toSet :=
  InflatedContSet.mono_subset (PolyZonotope.compactFactors_nominal pZ).subset
    (subset_refl _)


-- ==============================  `PolyZonotope.isCompact_toSet`  ============================== --
-- Authors:       Claude Opus 5.5
-- Written:       02-October-2026
-- Last update:   ---
-- Reviewed:      ---

/-- What this denotes is a nominal set plus an error box, so `InflatedContSet.isCompact_toSet`
carries compactness across: the nominal set is compact as over ℝ, the box by
Heine–Borel. -/
theorem PolyZonotope.isCompact_toSet (pZ : PolyZonotope (Vec 𝕋 n)) : IsCompact pZ.toSet :=
  InflatedContSet.isCompact_toSet pZ


-- =================================  `PolyZonotope.linComb_h`  ================================= --
-- Authors:       Claude Opus 5
-- Written:       02-September-2026
-- Last update:   05-September-2026
-- Reviewed:      ---

omit [SoundFloatArithmetic 𝕋] in
/-- The two incoming blocks, plus the fresh segment block the same size again. -/
@[simp] theorem PolyZonotope.linComb_h (pZ₁ pZ₂ : PolyZonotope (Vec 𝕋 n)) :
    (pZ₁.linComb pZ₂).h = pZ₁.h + pZ₂.h + (pZ₁.h + pZ₂.h + 1) := rfl


-- =================================  `PolyZonotope.linComb_q`  ================================= --
-- Authors:       Claude Opus 5
-- Written:       02-September-2026
-- Last update:   05-September-2026
-- Reviewed:      ---

omit [SoundFloatArithmetic 𝕋] in
/-- No fresh independent factor: the segment's own coefficient is dependent. -/
@[simp] theorem PolyZonotope.linComb_q (pZ₁ pZ₂ : PolyZonotope (Vec 𝕋 n)) :
    (pZ₁.linComb pZ₂).q = pZ₁.q + pZ₂.q := rfl


-- =================================  `PolyZonotope.mtimes_h`  ================================== --
-- Authors:       Claude Opus 5
-- Written:       02-September-2026
-- Last update:   05-September-2026
-- Reviewed:      ---

omit [SoundFloatArithmetic 𝕋] in
/-- `mtimes` does not change the dependent generator count -/
@[simp] theorem PolyZonotope.mtimes_h (M : Mat 𝕋 m n) (pZ : PolyZonotope (Vec 𝕋 n)) :
    (PolyZonotope.mtimes M pZ).h = pZ.h := rfl


-- =================================  `PolyZonotope.mtimes_q`  ================================== --
-- Authors:       Claude Opus 5
-- Written:       02-September-2026
-- Last update:   05-September-2026
-- Reviewed:      ---

omit [SoundFloatArithmetic 𝕋] in
/-- `mtimes` does not change the independent generator count -/
@[simp] theorem PolyZonotope.mtimes_q (M : Mat 𝕋 m n) (pZ : PolyZonotope (Vec 𝕋 n)) :
    (PolyZonotope.mtimes M pZ).q = pZ.q := rfl


-- ==================================  `PolyZonotope.plus_h`  =================================== --
-- Authors:       Claude Opus 5
-- Written:       02-September-2026
-- Last update:   05-September-2026
-- Reviewed:      ---

omit [SoundFloatArithmetic 𝕋] in
/-- `plus`'s dependent generator count is the sum of the two incoming ones -/
@[simp] theorem PolyZonotope.plus_h (pZ₁ pZ₂ : PolyZonotope (Vec 𝕋 n)) :
    (pZ₁.plus pZ₂).h = pZ₁.h + pZ₂.h := rfl


-- ==================================  `PolyZonotope.plus_q`  =================================== --
-- Authors:       Claude Opus 5
-- Written:       02-September-2026
-- Last update:   05-September-2026
-- Reviewed:      ---

omit [SoundFloatArithmetic 𝕋] in
/-- `plus`'s independent generator count is the sum of the two incoming ones -/
@[simp] theorem PolyZonotope.plus_q (pZ₁ pZ₂ : PolyZonotope (Vec 𝕋 n)) :
    (pZ₁.plus pZ₂).q = pZ₁.q + pZ₂.q := rfl


-- =============================  `PolyZonotope.quadMapE_nominal`  ============================== --
-- Authors:       Claude Opus 5
-- Written:       02-September-2026
-- Last update:   05-September-2026
-- Reviewed:      ---

/-- The exponent bookkeeping is the same term in both layers.

`quadMapE` is `rfl`-equal across the layers, being a sum of naturals either way. -/
theorem PolyZonotope.quadMapE_nominal (pZ : PolyZonotope (Vec 𝕋 n)) :
    PolyZonotope.quadMapE pZ = Real.PolyZonotope.quadMapE (nominal pZ) := rfl


-- ================================  `PolyZonotope.repTab_getD`  ================================ --
-- Authors:       Claude Opus 5.5
-- Written:       11-October-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The table agrees with the function it tabulates, which is all a reader of it needs. -/
theorem PolyZonotope.repTab_getD (E : Fin p → Fin h → ℕ) (l : Fin h) :
    (PolyZonotope.repTab E).getD l.val l = Real.PolyZonotope.rep E l := by
  simp [PolyZonotope.repTab, Array.getD_eq_getD_getElem?]


-- =============================  `PolyZonotope.restructure_outer`  ============================= --
-- Authors:       Claude Sonnet 5.5
-- Written:       02-October-2026
-- Last update:   ---
-- Reviewed:      ---

/-- Boxing the independent block is the step that widens; making the box dependent only adds
a zero to the error box. -/
theorem PolyZonotope.restructure_outer (pZ : PolyZonotope (Vec 𝕋 n)) :
    pZ.toSet ⊆ pZ.restructure.toSet :=
  (PolyZonotope.reduceBy_outer pZ _ _).trans (PolyZonotope.absorbRounding_outer _)

end


section

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- ==============================  `PolyZonotope.materialise_eq`  =============================== --
-- Authors:       Claude Opus 5
-- Written:       02-September-2026
-- Last update:   14-October-2026
-- Reviewed:      ---

omit [FloatOps 𝕋] in
/-- `materialise` is the identity: it changes only what running the definition costs. -/
@[simp] theorem PolyZonotope.materialise_eq (pZ : PolyZonotope (Vec 𝕋 n)) :
    pZ.materialise = pZ := by
  simp [PolyZonotope.materialise]


-- =================================  `PolyZonotope.nominal_E`  ================================= --
-- Authors:       Claude Opus 5
-- Written:       02-September-2026
-- Last update:   14-October-2026
-- Reviewed:      ---

/-- The nominal PolyZonotope's field `E`, so proofs can see through the instance. -/
theorem PolyZonotope.nominal_E [SoundFloatArithmetic 𝕋] (pZ : PolyZonotope (Vec 𝕋 n)) :
    (InflatedContSet.nominal pZ).E = pZ.E := rfl


-- =================================  `PolyZonotope.nominal_h`  ================================= --
-- Authors:       Claude Opus 5
-- Written:       02-September-2026
-- Last update:   14-October-2026
-- Reviewed:      ---

/-- The nominal PolyZonotope's field `h`, so proofs can see through the instance. -/
theorem PolyZonotope.nominal_h [SoundFloatArithmetic 𝕋] (pZ : PolyZonotope (Vec 𝕋 n)) :
    (InflatedContSet.nominal pZ).h = pZ.h := rfl


-- =================================  `PolyZonotope.nominal_p`  ================================= --
-- Authors:       Claude Opus 5
-- Written:       02-September-2026
-- Last update:   14-October-2026
-- Reviewed:      ---

/-- The nominal set's fields, so proofs can see through the instance. -/
theorem PolyZonotope.nominal_p [SoundFloatArithmetic 𝕋] (pZ : PolyZonotope (Vec 𝕋 n)) :
    (InflatedContSet.nominal pZ).p = pZ.p := rfl


-- =================================  `PolyZonotope.nominal_q`  ================================= --
-- Authors:       Claude Opus 5
-- Written:       02-September-2026
-- Last update:   14-October-2026
-- Reviewed:      ---

/-- The nominal PolyZonotope's field `q`, so proofs can see through the instance. -/
theorem PolyZonotope.nominal_q [SoundFloatArithmetic 𝕋] (pZ : PolyZonotope (Vec 𝕋 n)) :
    (InflatedContSet.nominal pZ).q = pZ.q := rfl


-- ==================================  `PolyZonotope.pick_p`  =================================== --
-- Authors:       Claude Sonnet 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- `pick` keeps the factor count. -/
theorem PolyZonotope.pick_p (pZ : PolyZonotope (Vec 𝕋 n)) (m : ℕ) (idx : Fin m → ℕ) :
    (pZ.pick m idx).p = pZ.p := by
  unfold PolyZonotope.pick; split_ifs <;> rfl


-- ================================  `PolyZonotope.construct_p`  ================================ --
-- Authors:       Claude Sonnet 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- `construct` keeps the factor count. -/
theorem PolyZonotope.construct_p (pZ : PolyZonotope (Vec 𝕋 n))
    (order : ℕ → Array (Array ℕ) → Array ℕ) : (pZ.construct order).p = pZ.p :=
  (PolyZonotope.pick_p _ _ _).trans (PolyZonotope.pick_p _ _ _)


-- ===========================  `PolyZonotope.reduceAdaptive_outer`  ============================ --
-- Authors:       Claude Sonnet 5.5
-- Written:       11-November-2026
-- Last update:   12-November-2026
-- Reviewed:      ---

/-- Boxing the selected generators and adding equal exponent columns only grow the set. -/
theorem PolyZonotope.reduceAdaptive_outer [SoundFloatArithmetic 𝕋] (pZ : PolyZonotope (Vec 𝕋 n))
    (diagpercent : 𝕋) (p : ℕ) : pZ.toSet ⊆ (pZ.reduceAdaptive diagpercent p).toSet := by
  rw [PolyZonotope.reduceAdaptive, PolyZonotope.materialise_eq]
  exact (PolyZonotope.reduceBy_outer pZ _ _).trans (PolyZonotope.compactGens_outer _)

end

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
