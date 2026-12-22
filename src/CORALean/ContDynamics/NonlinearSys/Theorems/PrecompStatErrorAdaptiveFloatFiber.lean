module

public import CORALean.ContDynamics.NonlinearSys.Operations.PrecompStatErrorAdaptiveFloat
public import CORALean.ContDynamics.NonlinearSys.Theorems.HessCenterTableEq
public import CORALean.ContSet.PolyZonotope.Float.Theorems.FiberMaterialise
public import CORALean.ContSet.PolyZonotope.Float.Theorems.QuadMapFiber
public import CORALean.ContSet.PolyZonotope.Float.Theorems.ReduceAdaptiveFiber

@[expose] public section

/-!
# The static error follows the start point's factors

`Vstat` holds the static error `½ (δ, 0)ᵀ H✱ (δ, 0)` of a start point `δ` at the point's own
factors: the reductions keep every fiber (`reduceAdaptive_fiber`), and the quadratic map keeps the
factors of its argument and adds new ones for its independent part (`quadMap_fiber`). So the end
set can add `Vstat` to the free motion by `exactPlus`, over the factors both share; the values of
the new ones belong to `δ` as well and so do not vary in time.

## Inputs
* `fm` – float Hessian model
* `xs` – linearization point
* `U` – input zonotope
* `redFactor` – reduction factor
* `p` – square root precision
* `Rdelta` – start set less the linearization point
* `α` – values of the factors, by position
* `δ` – point of the start set

## Hypotheses
* `hα` – the factors are in the unit box
* `hδ` – the point is in the start set at the factors `α`

## Conclusion
* the static error is in `Vstat` at factors that agree with `α` on those of the start set
-/

-- Authors:       Claude Sonnet 5.5, Claude Opus 5.6
-- Written:       11-November-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic Matrix

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The form `½ H` at `(δ, 0)` reads the state block of `H` alone. -/
private theorem aux_state_block (H : Mat 𝕋 (n + m) (n + m)) (δ : Vec ℝ n) : -- --- CONCL ---
    (Fin.append δ (0 : Vec ℝ m) ⬝ᵥ (Scalar.toRealMat H *ᵥ Fin.append δ (0 : Vec ℝ m)) / 2 : ℝ) =
      δ ⬝ᵥ (toRealMat (fun a b : Fin n => half (H (Fin.castAdd m a) (Fin.castAdd m b))) *ᵥ
        δ) := by -- --- PROOF ---
  have hentry : ∀ a b, Scalar.toRealMat H a b = toReal (H a b) := fun a b =>
    Scalar.toRealMat_apply H a b
  simp only [dotProduct, mulVec, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, hentry, toRealMat,
    toReal_half]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_div_assoc, Finset.sum_div]
  exact congrArg _ (Finset.sum_congr rfl fun b _ => by ring)


-- =======================================  MAIN THEOREM  ======================================= --

theorem NonlinearSys.FloatHessModel.precompStatErrorAdaptiveFloat_fiber
    (fm : NonlinearSys.FloatHessModel 𝕋 n m) (xs : Vec 𝕋 n) (U : Zonotope (Vec 𝕋 m))
    (redFactor : 𝕋) (p : ℕ) (Rdelta : PolyZonotope (Vec 𝕋 n)) {α : ℕ → ℝ} (hα : ∀ k, |α k| ≤ 1)
    {δ : Vec ℝ n} (hδ : δ ∈ Rdelta.fiber fun k => α k) : -- --- CONCL ---
    ∃ α' : ℕ → ℝ, (∀ k, |α' k| ≤ 1) ∧ (∀ k < Rdelta.p, α' k = α k) ∧
      (fun i => Fin.append δ (0 : Vec ℝ m) ⬝ᵥ (Scalar.toRealMat
        ((fm.hess (Interval.point xs) (Interval.point U.c) i).centerMat) *ᵥ
          Fin.append δ (0 : Vec ℝ m)) / 2)
        ∈ (fm.precompStatErrorAdaptiveFloat xs U redFactor p Rdelta).1.fiber
          fun k => α' k := by -- --- PROOF ---
  -- the start point is in the reduced start set at the same factors
  set Rred := Rdelta.reduceAdaptive (sqrtUp p redFactor) p with hRred
  have hred : δ ∈ Rred.fiber fun k : Fin Rdelta.p => α k :=
    PolyZonotope.reduceAdaptive_fiber Rdelta (sqrtUp p redFactor) p (fun k => hα k) hδ
  -- its image is in the quadratic map at them and at values of the new factors
  set q := Rred.q with hqdef
  set Qx : Fin n → Mat 𝕋 n n := fun i a b => half ((((fm.hessCenterTable xs U.c).get i).get
    (Fin.castAdd m a)).get (Fin.castAdd m b)) with hQx
  obtain ⟨γ, hγ, hq⟩ : ∃ γ : Fin (q + n) → ℝ, (∀ k, |γ k| ≤ 1) ∧
      Real.PolyZonotope.quadEval (fun k => toRealMat (Qx k)) δ ∈
        (PolyZonotope.quadMap Qx Rred).fiber
          (Fin.append (fun k : Fin Rdelta.p => α k) γ) :=
    PolyZonotope.quadMap_fiber Qx _ (fun k => hα k) hred
  -- both as one sequence of values, by position
  set α' : ℕ → ℝ := fun k => if h : k < Rdelta.p + (q + n) then
    (Fin.append (fun k : Fin Rdelta.p => α k) γ : Fin (Rdelta.p + (q + n)) → ℝ) ⟨k, h⟩
      else 0 with hα'
  have hb : ∀ k : Fin (Rdelta.p + (q + n)),
      |(Fin.append (fun k : Fin Rdelta.p => α k) γ : Fin (Rdelta.p + (q + n)) → ℝ) k| ≤ 1 :=
    Fin.addCases (fun k => by simpa using hα k) (fun k => by simpa using hγ k)
  have hbα : ∀ k, |α' k| ≤ 1 := by
    intro k
    by_cases h : k < Rdelta.p + (q + n)
    · simpa only [hα', dif_pos h] using hb ⟨k, h⟩
    · simp [hα', h]
  refine ⟨α', hbα, fun k hk => ?_, ?_⟩
  · have h : k < Rdelta.p + (q + n) := by omega
    simp only [hα', dif_pos h]
    exact Fin.append_left (fun k : Fin Rdelta.p => α k) γ ⟨k, hk⟩
  · have hfun : (fun k : Fin (Rdelta.p + (q + n)) => α' k) = Fin.append (fun k => α k) γ := by
      funext k
      simp only [hα', dif_pos k.isLt]
    -- the static error is the quadratic map at the halved state block
    have hst : (fun i => Fin.append δ (0 : Vec ℝ m) ⬝ᵥ (Scalar.toRealMat
        ((fm.hess (Interval.point xs) (Interval.point U.c) i).centerMat) *ᵥ
          Fin.append δ (0 : Vec ℝ m)) / 2)
        = Real.PolyZonotope.quadEval (fun k => toRealMat (Qx k)) δ := by
      funext i
      simp only [hQx, NonlinearSys.FloatHessModel.hessCenterTable_eq]
      exact aux_state_block _ δ
    rw [hst]
    refine PolyZonotope.reduceAdaptive_fiber (PolyZonotope.quadMap Qx
      Rred).materialise (sqrtUp p redFactor) p
        (fun k => hbα k) ?_
    have hm := PolyZonotope.fiber_materialise (PolyZonotope.quadMap Qx
      Rred) (fun k => α' k)
    refine hm.symm ▸ ?_
    exact (congrArg (fun a => Real.PolyZonotope.quadEval (fun k => toRealMat (Qx k)) δ ∈
      (PolyZonotope.quadMap Qx Rred).fiber a)
        hfun).mpr hq

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
