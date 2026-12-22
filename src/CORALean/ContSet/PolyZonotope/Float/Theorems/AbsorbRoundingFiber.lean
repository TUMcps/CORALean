module

public import CORALean.ContSet.PolyZonotope.Float.Operations.AbsorbRounding
public import CORALean.ContSet.PolyZonotope.Float.Theorems.AbsLeErrorBound
public import CORALean.ContSet.PolyZonotope.Float.Theorems.MemFiberIff
public import CORALean.ContSet.PolyZonotope.Float.Theorems.NominalPointEq
public import CORALean.ContSet.PolyZonotope.Real.Operations.IdentE
public import CORALean.ContSet.PolyZonotope.Real.Theorems.MonomialIdentE
public import CORALean.ContSet.PolyZonotope.Real.Theorems.MonomialPlusELeft
public import CORALean.ContSet.PolyZonotope.Real.Theorems.MonomialPlusERight
public import CORALean.ContSet.Zonotope.Real.Theorems.AbsCoefficientLeOne
public import CORALean.ContSet.Zonotope.Real.Theorems.MulCoefficient
public import CORALean.ContSet.Zonotope.Real.Theorems.SumDiagonalMul

@[expose] public section

/-!
# `absorbRounding` keeps the factors of a point

A point of the fiber of `pZ` at the factor values `a` is the nominal point of the absorbed set at
`a` followed by values of the new factors: the old independent coefficients, and one coefficient
per coordinate placing that coordinate's error in its new generator. `coefficient` supplies the
last, and `errorBound` rounds nothing, so it always fits.

## Inputs
* `pZ` – polynomial zonotope
* `a` – value of the dependent factors
* `x` – point

## Hypotheses
* `hx` – `x` is in the fiber at `a`

## Conclusion
* the point is the absorbed set's nominal point at `a` and values of the new factors
-/

-- Authors:       Claude Opus 5, Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Pointwise FloatOps SoundFloatArithmetic InflatedContSet

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

omit [SoundFloatArithmetic 𝕋] in
/-- `Fin.sum_univ_add` at `absorbRounding`'s generator count, stated through the
projection because that is the form the goal has and simp will not rewrite a
binder's type. -/
private theorem PolyZonotope.aux_sum_univ_absorbRounding {pZ : PolyZonotope (Vec 𝕋 n)}
    (f : Fin (pZ.h + (pZ.q + n)) → ℝ) :
    ∑ l : Fin pZ.absorbRounding.h, f l
      = ∑ l, f (Fin.castAdd (pZ.q + n) l) + ∑ l, f (Fin.natAdd pZ.h l) :=
  Fin.sum_univ_add f


-- =======================================  MAIN THEOREM  ======================================= --

-- the error box is freed into `n` fresh factors, one per coordinate
theorem PolyZonotope.absorbRounding_fiber (pZ : PolyZonotope (Vec 𝕋 n)) {a : Fin pZ.p → ℝ}
    {x : Vec ℝ n} (hx : x ∈ pZ.fiber a) : -- --- CONCL ---
    ∃ γ : Fin (pZ.q + n) → ℝ, (∀ k, |γ k| ≤ 1) ∧
      x = pZ.absorbRounding.nominal.point (Fin.append a γ) := by -- --- PROOF ---
  obtain ⟨β, hβ, e, he, hxe⟩ := (PolyZonotope.mem_fiber_iff _ _ _).mp hx
  have hbound : ∀ i, |e i| ≤ toReal (PolyZonotope.errorBound pZ.I_error i) :=
    fun i => PolyZonotope.abs_le_errorBound he i
  refine ⟨Fin.append β
    (fun i => Real.Zonotope.coefficient (toReal (PolyZonotope.errorBound pZ.I_error i)) (e i)),
    ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_)
    · simpa only [Fin.append_left] using hβ j
    · simp only [Fin.append_right]
      exact Real.Zonotope.abs_coefficient_le_one
        ((abs_nonneg _).trans (hbound j)) (hbound j)
  -- the diagonal block reproduces `e` exactly, coordinate by coordinate
  · funext i
    have hd : ∑ l, Matrix.diagonal (toRealVec (PolyZonotope.errorBound pZ.I_error)) i l
        * Real.Zonotope.coefficient (toReal (PolyZonotope.errorBound pZ.I_error l)) (e l)
          = e i := by
      rw [Real.Zonotope.sum_diagonal_mul]
      exact Real.Zonotope.mul_coefficient (hbound i)
    rw [hxe]
    repeat rw [PolyZonotope.nominal_point_eq]
    simp only [Pi.add_apply]
    rw [PolyZonotope.aux_sum_univ_absorbRounding]
    simp only [PolyZonotope.absorbRounding, Real.PolyZonotope.monomial_plusE_left,
      Real.PolyZonotope.monomial_plusE_right, Real.PolyZonotope.monomial_identE,
      Fin.append_left, Fin.append_right]
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, toReal_diagonalBlock]
    rw [hd]
    ring

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
