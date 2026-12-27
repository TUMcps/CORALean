module

public import CORALean.ContDynamics.NonlinearSys.Definitions.FloatHessModel

@[expose] public section

/-!
# What a float run is told about the field's third derivative

A `FloatHessModel` with one more interval extension: of the third derivatives of each component
`fᵢ` in the stacked `z = (x, u)`, over a box `X × U`, CORA's `sys.thirdOrderTensor`. It is what the
tensor order 3 spends: the second-order term is the Hessian at the expansion point, and what is
left is `1/6 Σⱼ dzⱼ dzᵀ Tᵢⱼ dz` with `Tᵢⱼ` from the boxes (Taylor's theorem with Lagrange's
remainder, on the segment from the point). The boxes come as a value or not at all: a box on which
a tree is not smooth has none.
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float Matrix

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- ========================================  MAIN TYPE  ========================================= --

/-- A `FloatHessModel` with interval extensions of `∂³fᵢ/∂zⱼ∂z²`, `z = (x, u)`, over a box of states
and a box of inputs, where they exist. -/
structure NonlinearSys.FloatThirdModel (𝕋 : Type) (n m : ℕ)
    extends NonlinearSys.FloatHessModel 𝕋 n m where
  third : Interval (Vec 𝕋 n) → Interval (Vec 𝕋 m) →
    Option (Fin n → Fin (n + m) → Interval (Mat 𝕋 (n + m) (n + m)))

/-- `fm` encloses `sys` as a `FloatHessModel` does, and where the boxes of the third derivatives
exist and `fm.dom` accepts the point, they and the derivatives at the point expand `f` about it. -/
structure NonlinearSys.FloatThirdModel.Encloses (fm : NonlinearSys.FloatThirdModel 𝕋 n m)
    (sys : NonlinearSys n m) : Prop
    extends hessModel : NonlinearSys.FloatHessModel.Encloses fm.toFloatHessModel sys where
  third_mem (X : Interval (Vec 𝕋 n)) (U : Interval (Vec 𝕋 m)) (xs : Vec 𝕋 n) (us : Vec 𝕋 m) :
    ∀ T ∈ fm.third X U, fm.dom (Interval.point xs) (Interval.point us) = true →
    toRealVec xs ∈ X.toSet → toRealVec us ∈ U.toSet → ∀ x ∈ X.toSet, ∀ u ∈ U.toSet,
      ∃ Jx ∈ (fm.jacX (Interval.point xs) (Interval.point us)).toSet,
      ∃ Ju ∈ (fm.jacU (Interval.point xs) (Interval.point us)).toSet,
      ∃ H : Fin n → Mat ℝ (n + m) (n + m),
        (∀ i, H i ∈ (fm.hess (Interval.point xs) (Interval.point us) i).toSet) ∧
      ∃ C : Fin n → Fin (n + m) → Mat ℝ (n + m) (n + m), (∀ i j, C i j ∈ (T i j).toSet) ∧
        sys.f x u - sys.f (toRealVec xs) (toRealVec us)
          = Jx *ᵥ (x - toRealVec xs) + Ju *ᵥ (u - toRealVec us)
            + fun i => Fin.append (x - toRealVec xs) (u - toRealVec us)
                ⬝ᵥ (H i *ᵥ Fin.append (x - toRealVec xs) (u - toRealVec us)) / 2
              + (∑ j, Fin.append (x - toRealVec xs) (u - toRealVec us) j
                * (Fin.append (x - toRealVec xs) (u - toRealVec us)
                  ⬝ᵥ (C i j *ᵥ Fin.append (x - toRealVec xs) (u - toRealVec us)))) / 6

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
