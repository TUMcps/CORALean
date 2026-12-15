module

public import CORALean.ContSet.Taylm.Float.Operations.ConstSparse
public import CORALean.ContSet.Taylm.Float.Operations.ExpansionHull
public import CORALean.ContSet.Taylm.Float.Operations.PlusScalar
public import CORALean.ContSet.Taylm.Float.Operations.Scale
public import CORALean.ContSet.Taylm.Float.Operations.TaylorCoefRange
public import CORALean.ContSet.Taylm.Float.Operations.TimesMerged

@[expose] public section

/-!
# `Taylm.composeLagrange`

An elementary function `f` of a Taylor model `T` as CORA.cpp's `priv_compose` expands it [1]: the
series `Σₖ aₖ (T - c)ᵏ` up to the order `N` of `T` around its constant term `c`, `aₖ` the centers
of the coefficients `f⁽ᵏ⁾(c) / k!`, and the Lagrange remainder `a · B((T - c)ᴺ⁺¹)`: `a` the
coefficient `N + 1` over the hull of `c` and the range of `T` (`Taylm.expansionHull`), `B` the
monomial bounds of the power formed at the order `2N`. CORA.cpp's products, sums and coefficients
(`Taylm.timesMerged`, `Taylm.plusMerged`, `Taylm.taylorCoefRange`): bit for bit CORA.cpp's at
round-to-nearest. No enclosure at a guaranteed format (the centers, binary64's `π`); CORALean's
`Taylm.compose`, with its remainder `D · B^(N+1) / (N+1)!` and directed rounding, is the one.

## Inputs
* `p` – the first tuning parameter of the interval functions
* `k` – the second tuning parameter of the interval functions
* `f` – the function
* `T` – Taylor model

## Output
* the series, and the remainder interval it leaves

## References

* [1] [K. Makino and M. Berz. "Taylor Models and Other Validated Functional Inclusion Methods".
      International Journal of Pure and Applied Mathematics,
      2003.](../../../../../../references/2003/makino-ijpam-taylor-models.md)
-/

-- Authors:       Claude Opus 5.5
-- Written:       15-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- CORA.cpp's `aux_series`: from the constant `a₀` and the power `1`, for `j = 1, …, N` the power
times `T₀` and the sum plus the power times `aⱼ`, each coefficient the center of its interval;
the series and the last power `T₀ᴺ`. -/
@[step_of Taylm.composeLagrange]
def Taylm.step_series (T₀ : Taylm 𝕋 n) (a : List (Interval 𝕋)) : Taylm 𝕋 n × Taylm 𝕋 n :=
  let N := T₀.maxOrder
  let center := fun I : Interval 𝕋 => half (addUp I.inf I.sup)
  let start := (Taylm.constSparse n (center (a.getD 0 ⟨zero, zero⟩)) N,
    Taylm.constSparse n one N)
  (List.range N).foldl (fun acc j =>
    let power := Taylm.timesMerged N acc.2 T₀
    (acc.1.plusMerged (power.scale (center (a.getD (j + 1) ⟨zero, zero⟩))), power)) start

/-- CORA.cpp's `aux_lagrange`: the coefficient interval `a` times the monomial bounds of
`T₀ᴺ⁺¹`, formed as `1 · T₀ᴺ · T₀` at the order `2N`. -/
@[step_of Taylm.composeLagrange]
def Taylm.step_lagrange (T₀ power : Taylm 𝕋 n) (a : Interval 𝕋) : Interval 𝕋 :=
  let M := 2 * T₀.maxOrder
  let wide := Taylm.timesMerged M (Taylm.timesMerged M (Taylm.constSparse n one M) power) T₀
  Taylm.timesZeroInf a wide.boundsMono


-- =====================================  MAIN DEFINITION  ====================================== --

def Taylm.composeLagrange (p k : ℕ) (f : Taylm.TaylorFunction) (T : Taylm 𝕋 n) :
    Taylm 𝕋 n × Interval 𝕋 :=
  -- 1. the expansion point `c`, the constant term, and the hull `H` of `c` and the range
  let c := T.constTerm
  let H := T.expansionHull
  -- 2. the series in `T - c` with the coefficients at `c`, and the power `(T - c)ᴺ`
  let T₀ := T.plusScalar (neg c)
  let S := Taylm.step_series T₀ (Taylm.taylorCoefRange p k f ⟨c, c⟩ T.maxOrder)
  -- 3. the coefficient `N + 1` over the hull
  let a := (Taylm.taylorCoefRange p k f H (T.maxOrder + 1)).getLastD ⟨zero, zero⟩
  -- 4. the series and its remainder
  (S.1, Taylm.step_lagrange T₀ S.2 a)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
