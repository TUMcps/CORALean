module

public import CORALean.ContSet.Taylm.Float.Operations.BoundsMono
public import CORALean.ContSet.Taylm.Float.Operations.ConstSparse
public import CORALean.ContSet.Taylm.Float.Operations.ExpansionHull
public import CORALean.ContSet.Taylm.Float.Operations.PlusMerged
public import CORALean.ContSet.Taylm.Float.Operations.PlusScalar
public import CORALean.ContSet.Taylm.Float.Operations.Scale
public import CORALean.ContSet.Taylm.Float.Operations.TaylorCoefRange
public import CORALean.ContSet.Taylm.Float.Operations.TimesMerged

@[expose] public section

/-!
# `Taylm.composeLagrange`

An elementary function `f` of a Taylor model `T` in the order of CORA.cpp's `priv_compose` [1]: the
series `Σₖ aₖ (T - c)ᵏ` up to the order `N` of `T` around its constant term `c`, `aₖ` the centers
of the coefficients `f⁽ᵏ⁾(c) / k!`, and the signed Lagrange remainder `a · B((T - c)ᴺ⁺¹)`: `a` the
coefficient `N + 1` over the hull of `c` and the range of `T` (`Taylm.expansionHull`), `B` the
monomial bounds of the power formed at the order `2N`. CORA.cpp drops the distance of a coefficient
from the center of its interval; it is added here (`Taylm.step_width`), and is `0` at
round-to-nearest, where the numbers stay CORA.cpp's bit for bit. `Taylm.elemLagrange_outer` is the
enclosure.

## Inputs
* `p` – the first tuning parameter of the interval functions
* `k` – the second tuning parameter of the interval functions
* `f` – the function
* `T` – Taylor model

## Output
* the series, and the remainder interval it leaves; `none` where the function is not certified
  smooth on the hull

## References

* [1] [K. Makino and M. Berz. "Taylor Models and Other Validated Functional Inclusion Methods".
      International Journal of Pure and Applied Mathematics,
      2003.](../../../../../../references/2003/makino-ijpam-taylor-models.md)
-/

-- Authors:       Claude Opus 5.5
-- Written:       15-December-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- What the center `(inf + sup) / 2` of a coefficient leaves out, the interval minus the center:
`[0, 0]` at round-to-nearest, where the ends agree. -/
@[step_of Taylm.composeLagrange]
def Taylm.step_width (I : Interval 𝕋) : Interval 𝕋 :=
  let c := half (addUp I.inf I.sup)
  ⟨subDown I.inf c, subUp I.sup c⟩


/-- One pass of CORA.cpp's `aux_series`: the power times `T₀`, and the sum plus the power times the
center of the next coefficient; what the center leaves out, times the bounds of the power, joins
the remainder. -/
@[step_of Taylm.composeLagrange]
def Taylm.step_seriesNext (N : ℕ) (T₀ : Taylm 𝕋 n) (a : List (Interval 𝕋))
    (acc : Taylm 𝕋 n × Taylm 𝕋 n) (j : ℕ) : Taylm 𝕋 n × Taylm 𝕋 n :=
  let I := a.getD (j + 1) ⟨zero, zero⟩
  let power := Taylm.timesMerged N acc.2 T₀
  ((acc.1.plusMerged (power.scale (half (addUp I.inf I.sup)))).widened
    (Taylm.timesZeroInf (Taylm.step_width I) power.boundsMono), power)


/-- CORA.cpp's `aux_series`: from the constant `a₀` and the power `1`, for `j = 1, …, N` the power
times `T₀` and the sum plus the power times `aⱼ`; the series and the last power `T₀ᴺ`. -/
@[step_of Taylm.composeLagrange]
def Taylm.step_series (T₀ : Taylm 𝕋 n) (a : List (Interval 𝕋)) : Taylm 𝕋 n × Taylm 𝕋 n :=
  let N := T₀.maxOrder
  let I := a.getD 0 ⟨zero, zero⟩
  (List.range N).foldl (Taylm.step_seriesNext N T₀ a)
    ((Taylm.constSparse n (half (addUp I.inf I.sup)) N).widened (Taylm.step_width I),
      Taylm.constSparse n one N)


/-- CORA.cpp's `aux_lagrange`: the coefficient interval `a` times the monomial bounds of
`T₀ᴺ⁺¹`, formed as `1 · T₀ᴺ · T₀` at the order `2N`. -/
@[step_of Taylm.composeLagrange]
def Taylm.step_lagrange (T₀ power : Taylm 𝕋 n) (a : Interval 𝕋) : Interval 𝕋 :=
  let M := 2 * T₀.maxOrder
  let wide := Taylm.timesMerged M (Taylm.timesMerged M (Taylm.constSparse n one M) power) T₀
  Taylm.timesZeroInf a wide.boundsMono


-- =====================================  MAIN DEFINITION  ====================================== --

def Taylm.composeLagrange (p k : ℕ) (f : Taylm.TaylorFunction) (T : Taylm 𝕋 n) :
    Option (Taylm 𝕋 n × Interval 𝕋) :=
  -- 1. the expansion point `c`, the constant term, and the hull `H` of `c` and the range
  let c := T.constTerm
  let H := T.expansionHull
  -- 2. the coefficients at `c` and, up to one order more, over the hull
  (Taylm.taylorCoefRange p k f ⟨c, c⟩ T.maxOrder).bind fun a =>
    (Taylm.taylorCoefRange p k f H (T.maxOrder + 1)).map fun A =>
      -- 3. the series in `T - c`, and the power `(T - c)ᴺ`
      let T₀ := T.plusScalar (neg c)
      let S := Taylm.step_series T₀ a
      -- 4. the series and its remainder with the coefficient `N + 1` over the hull
      (S.1, Taylm.step_lagrange T₀ S.2 (A.getD (T.maxOrder + 1) ⟨zero, zero⟩))

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
