module

public import CORALean.ContDynamics.NonlinearSys.NonlinearSys
public import CORALean.ContSet.Interval.Float.Instances

@[expose] public section

/-!
# What a float run is told about the field

`NonlinearSys` stores `f` over ℝ, which no float run can evaluate. A `FloatModel` is what it
evaluates instead: interval extensions of `f` and of its two Jacobian blocks over a box `X × U`.
`dom` tells on which boxes: a field with a division, a `tan` or a `log` has no enclosure on a box
that leaves its domain, so every algorithm asks `dom` of each box its guarantee uses, and fails
where it is `false`. `Encloses` ties the model to `f` on those boxes. The Jacobian is asked for as a
*slope* enclosure, which the mean value theorem gives over a convex box (`Encloses.of_hasFDerivAt`).
The price: `slopeRemainder` is `O(‖δ‖)` in the deviation from the expansion point, CORA's Hessian
bound [1, Prop. 1] `O(‖δ‖²)`; `FloatHessModel` adds the Hessian.

## References

* [1] [M. Althoff, O. Stursberg and M. Buss. "Reachability Analysis of Nonlinear Systems with
      Uncertain Parameters using Conservative Linearization". Proceedings of the IEEE Conference on
      Decision and Control,
      2008.](../../../../../references/2008/althoff-cdc-conservative-linearization.md)
-/

-- Authors:       Claude Opus 5.5
-- Written:       01-October-2026
-- Last update:   21-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float Matrix

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- ========================================  MAIN TYPE  ========================================= --

/-- Interval extensions of a field `f` and of its Jacobian blocks `∂f/∂x`,
`∂f/∂u`, each over a box of states `X` and a box of inputs `U`, and the boxes they hold on. -/
structure NonlinearSys.FloatModel (𝕋 : Type) (n m : ℕ) where
  f : Interval (Vec 𝕋 n) → Interval (Vec 𝕋 m) → Interval (Vec 𝕋 n)
  jacX : Interval (Vec 𝕋 n) → Interval (Vec 𝕋 m) → Interval (Mat 𝕋 n n)
  jacU : Interval (Vec 𝕋 n) → Interval (Vec 𝕋 m) → Interval (Mat 𝕋 n m)
  dom : Interval (Vec 𝕋 n) → Interval (Vec 𝕋 m) → Bool := fun _ _ => true

/-- `fm` encloses `sys` over every box `fm.dom` accepts: its value, the slope between two points of
the box, and `f` is Lipschitz in the state a little beyond the box. Trusted unless proved, as
`dynModelFloat_encloses` and `vdpModel_encloses` do. See the README's trust base. -/
structure NonlinearSys.FloatModel.Encloses (fm : NonlinearSys.FloatModel 𝕋 n m)
    (sys : NonlinearSys n m) : Prop where
  f_mem (X : Interval (Vec 𝕋 n)) (U : Interval (Vec 𝕋 m)) : fm.dom X U = true →
    ∀ x ∈ X.toSet, ∀ u ∈ U.toSet, sys.f x u ∈ (fm.f X U).toSet
  slope_mem (X : Interval (Vec 𝕋 n)) (U : Interval (Vec 𝕋 m)) : fm.dom X U = true →
    ∀ x ∈ X.toSet, ∀ x' ∈ X.toSet, ∀ u ∈ U.toSet, ∀ u' ∈ U.toSet,
      ∃ Jx ∈ (fm.jacX X U).toSet, ∃ Ju ∈ (fm.jacU X U).toSet,
        sys.f x u - sys.f x' u' = Jx *ᵥ (x - x') + Ju *ᵥ (u - u')
  lipschitz_near (X : Interval (Vec 𝕋 n)) (U : Interval (Vec 𝕋 m)) : fm.dom X U = true →
    ∃ r > 0, ∃ L ≥ 0, ∀ x ∈ Metric.thickening r X.toSet, ∀ x' ∈ Metric.thickening r X.toSet,
      ∀ u ∈ U.toSet, ‖sys.f x u - sys.f x' u‖ ≤ L * ‖x - x'‖

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
