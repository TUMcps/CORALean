module

public import CORALean.ContSet.Interval.Float.Operations.MatPlus
public import CORALean.ContSet.Interval.Float.Operations.Smul
public import CORALean.ContSet.Interval.Float.Operations.SumTermsMat
public import CORALean.ContSet.Zonotope.Float.Operations.OfEntryBoundsMat

@[expose] public section

/-!
# `Zonotope.ofOneParamPoly`, over a floating-point scalar

`Real.Zonotope.ofOneParamPoly` at matrices, rounded, with a rest: a matrix zonotope that holds
`∑ₗ βˡ Vₗ + e` for every `β ∈ [-1, 1]`, every `Vₗ` in `vₗ` and every `e` in the box `E`. As in the
proof of [1, Thm. 1], an odd power of `β` ranges over `[-1, 1]` and an even one over `[0, 1]`.

## Inputs
* `v` – interval matrices of the coefficients
* `η` – degree of the polynomial
* `E` – box of the rest

## Output
* matrix zonotope of one generator per power

## References

* [1] [M. Althoff and J. M. Dolan. "Reachability Computation of Low-Order Models for the Safety
      Verification of High-Order Road Vehicle Models". 2012 American Control Conference (ACC),
      2012.](../../../../../../references/2012/althoff-acc-low-order-models.md)
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `v₀` and half of every even coefficient as the center, the odd coefficients and the halves as
generators, the rest `E` in the box. -/
def Zonotope.ofOneParamPoly (v : ℕ → Interval (Mat 𝕋 n n)) (η : ℕ)
    (E : Interval (Mat 𝕋 n n)) : Zonotope (Mat 𝕋 n n) :=
  let halfV := fun l => Interval.smul (half one) (half one) (v l)
  let c := Interval.matPlus (v 0) (Interval.sumTermsMat (fun l => halfV (2 * (l + 1))) (η / 2))
  let g := fun j : Fin η => if Odd (j.val + 1) then v (j.val + 1) else halfV (j.val + 1)
  Zonotope.ofEntryBoundsMat c.inf c.sup (fun j => (g j).inf) (fun j => (g j).sup) E

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
