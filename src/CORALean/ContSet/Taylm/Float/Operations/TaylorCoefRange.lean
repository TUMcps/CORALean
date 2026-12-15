module

public import CORALean.ContSet.Interval.Float.Operations.Acos
public import CORALean.ContSet.Interval.Float.Operations.Asin
public import CORALean.ContSet.Interval.Float.Operations.Atan
public import CORALean.ContSet.Interval.Float.Operations.Basic
public import CORALean.ContSet.Interval.Float.Operations.Log
public import CORALean.ContSet.Taylm.Float.Definitions.TaylorFunction
public import CORALean.ContSet.Taylm.Float.Operations.TimesZeroInf
public import CORALean.Global.Float.IntRound
public import CORALean.Global.Float.PiBinary64
public import CORALean.Global.Float.SinCos
public import CORALean.Global.Float.SqrtDownCora
public import CORALean.Global.Float.Tan
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `Taylm.taylorCoefRange`

The Taylor coefficients `aₖ = f⁽ᵏ⁾(x) / k!`, `k = 0, …, N`, of an elementary function `f` for every
`x` of an interval `X`, as CORA.cpp's `priv_taylor_coefficients` computes them: for a closed form
of the derivatives (`sin`, `cos`, `exp`, `log`, `sinh`, `cosh`, `1 / x`) its range over `X` as
CORA.cpp's `Expr` encloses it, times `1 / k!`; for `tan`, `tanh`, `asin`, `acos`, `atan` and
`sqrt` its recurrences and `aux_sqrt`. The ranges are CORA.cpp's: end values, the peaks of `sin`
and `cos` against binary64's `π` (`piBinary64`), the operations of `Interval` for `log`, `asin`,
`acos`, `atan`, `sinh`, `cosh`, `tanh`. Bit for bit CORA.cpp's at round-to-nearest; with the
double `π`, no enclosure at a guaranteed format.

## Inputs
* `p` – the first tuning parameter of the interval functions (ignored at a format's own functions)
* `k` – the second tuning parameter of the interval functions
* `f` – the function
* `X` – the interval of `x`
* `N` – the highest order

## Output
* the `N + 1` intervals `a₀, …, a_N`
-/

-- Authors:       Claude Opus 5.5
-- Written:       15-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- CORA.cpp's `priv_has_peak`: whether `[l, h]` holds a point `off + 2π j`, read as the integers
`⌈(l - off) / 2π⌉ ≤ ⌊(h - off) / 2π⌋` of the two quotients. -/
@[step_of Taylm.taylorCoefRange]
def Taylm.step_hasPeak (l h off : 𝕋) : Bool :=
  let twoPi := addUp piBinary64 piBinary64
  (⌈ToRat.toRat (divDown (subDown l off) twoPi)⌉ ≤ ⌊ToRat.toRat (divUp (subUp h off) twoPi)⌋ :
    Bool)

/-- CORA.cpp's `priv_trig`: the range of `sin` over `a` (of `cos`, as `sin(x + π/2)`, if
`cosine`): the values at the ends, `-1` where a minimum lies inside and `1` where a maximum does,
a range as wide as `2π` holding both. -/
@[step_of Taylm.taylorCoefRange]
def Taylm.step_rangeTrig (p : ℕ) (cosine : Bool) (a : Interval 𝕋) : Interval 𝕋 :=
  let π := piBinary64 (𝕋 := 𝕋)
  -- 1. the ranges that hold a maximum, and those that hold a minimum
  let phase := if cosine then half π else zero
  let l := addDown a.inf phase
  let h := addUp a.sup phase
  let wide := le (addUp π π) (subDown h l)
  let top := wide || Taylm.step_hasPeak l h (half π)
  let bottom := wide || Taylm.step_hasPeak l h (neg (half π))
  -- 2. the function at the two ends
  let lower := if cosine then minimum (cosDown p a.inf) (cosDown p a.sup)
    else minimum (sinDown p a.inf) (sinDown p a.sup)
  let upper := if cosine then maximum (cosUp p a.inf) (cosUp p a.sup)
    else maximum (sinUp p a.inf) (sinUp p a.sup)
  -- 3. the smaller end value, or `-1`; 4. the larger one plus `0`, or `1`
  ⟨if bottom then neg one else lower, if top then one else addUp upper zero⟩

/-- `F`, an operation of `Interval`, on the range `a` of one coordinate: CORA.cpp's
`priv_interval_function`. -/
@[step_of Taylm.taylorCoefRange]
def Taylm.step_rangeOf (F : Interval (Vec 𝕋 1) → Interval (Vec 𝕋 1)) (a : Interval 𝕋) :
    Interval 𝕋 :=
  let R := F ⟨fun _ => a.inf, fun _ => a.sup⟩
  ⟨R.inf 0, R.sup 0⟩

/-- The product of two ranges, CORA.cpp's `Range * Range`: the smallest and the largest of the four
corner products, the first two compared, then the last two, then the two results. -/
@[step_of Taylm.taylorCoefRange]
def Taylm.step_rangeMul (a b : Interval 𝕋) : Interval 𝕋 :=
  ⟨minimum (minimum (mulDown a.inf b.inf) (mulDown a.inf b.sup))
      (minimum (mulDown a.sup b.inf) (mulDown a.sup b.sup)),
    maximum (maximum (mulUp a.inf b.inf) (mulUp a.inf b.sup))
      (maximum (mulUp a.sup b.inf) (mulUp a.sup b.sup))⟩

/-- A range scaled by a number, CORA.cpp's `Range * s`: the ends swapped for a negative `s`. -/
@[step_of Taylm.taylorCoefRange]
def Taylm.step_rangeScale (a : Interval 𝕋) (s : 𝕋) : Interval 𝕋 :=
  if le zero s then ⟨mulDown a.inf s, mulUp a.sup s⟩ else ⟨mulDown a.sup s, mulUp a.inf s⟩

/-- CORA.cpp's `priv_power` at `j ≥ 1`: `x ^ j` by repeated squaring, the result taking the base at
every set bit (the first time as it is), the base squared while bits remain; the first argument
bounds the passes. -/
@[step_of Taylm.taylorCoefRange]
def Taylm.step_powSquare : ℕ → Option 𝕋 → 𝕋 → ℕ → Option 𝕋
  | 0, r, _, _ => r
  | fuel + 1, r, b, j =>
    if j = 0 then r
    else
      let r' := if j % 2 = 1 then some ((r.map fun r => mulUp r b).getD b) else r
      let b' := if 1 < j then mulUp b b else b
      Taylm.step_powSquare fuel r' b' (j / 2)

/-- CORA.cpp's `priv_pow` at `j ≥ 0`: `1` at `j = 0`, the powers of the ends for an odd `j`, and for
an even one their smaller (`0` where the range holds `0`) and their larger. -/
@[step_of Taylm.taylorCoefRange]
def Taylm.step_rangePow (a : Interval 𝕋) (j : ℕ) : Interval 𝕋 :=
  let lo := (Taylm.step_powSquare j none a.inf j).getD one
  let hi := (Taylm.step_powSquare j none a.sup j).getD one
  if j = 0 then ⟨one, one⟩
  else if j % 2 = 1 then ⟨lo, hi⟩
  else ⟨if le a.inf zero && le zero a.sup then zero else minimum lo hi, maximum lo hi⟩

/-- CORA.cpp's `priv_pow` at `-j`, `j ≥ 1`: `priv_div` of `1` by the `j`-th power, the product with
the reciprocal range `[1 / hi, 1 / lo]`. -/
@[step_of Taylm.taylorCoefRange]
def Taylm.step_rangePowNeg (a : Interval 𝕋) (j : ℕ) : Interval 𝕋 :=
  let P := Taylm.step_rangePow a j
  Taylm.step_rangeMul ⟨one, one⟩ ⟨divDown one P.sup, divUp one P.inf⟩

/-- The constant `c = (-1)(-2)⋯(-j)` of CORA.cpp's `aux_power(x, j, -1)`, the product taken
from the left in doubles: the factor of the derivative `c x^(-1-j)` of `1 / x`. -/
@[step_of Taylm.taylorCoefRange]
def Taylm.step_inverseConst (j : ℕ) : 𝕋 :=
  (List.range j).foldl (fun c i => mulUp c (subUp (neg one) (intUp i))) one

/-- The range over `X` of the `j`-th derivative of `f`, where CORA.cpp writes it in closed form
(`aux_derivative`): `sin(x + jπ/2)`, `cos(x + jπ/2)`, `exp`, `sinh` or `cosh` by the parity of
`j`, `log` and then `c x^(-j)`, and `c x^(-1-j)` for `1 / x`; `0` for the others. -/
@[step_of Taylm.taylorCoefRange]
def Taylm.step_derivRange (p k : ℕ) (f : Taylm.TaylorFunction) (X : Interval 𝕋) (j : ℕ) :
    Interval 𝕋 :=
  -- the shift `jπ/2`, `j π` then halved in doubles; `x + 0` is `x`
  let shift := half (mulUp (intUp j) piBinary64)
  let shifted : Interval 𝕋 := if j = 0 then X else ⟨addDown X.inf shift, addUp X.sup shift⟩
  match f with
  | .sin => Taylm.step_rangeTrig p false shifted
  | .cos => Taylm.step_rangeTrig p true shifted
  | .exp => ⟨expDown p X.inf, expUp p X.sup⟩
  | .sinh => Taylm.step_rangeOf (if j % 2 = 0 then Interval.sinh p else Interval.cosh p) X
  | .cosh => Taylm.step_rangeOf (if j % 2 = 0 then Interval.cosh p else Interval.sinh p) X
  | .log => if j = 0 then Taylm.step_rangeOf (Interval.log p k) X
    else Taylm.step_rangeScale (Taylm.step_rangePowNeg X j) (Taylm.step_inverseConst (j - 1))
  | .inverse => Taylm.step_rangeScale (Taylm.step_rangePowNeg X (j + 1))
    (Taylm.step_inverseConst j)
  | _ => ⟨zero, zero⟩

/-- CORA.cpp's `aux_closed`: the ranges of the closed form at `j = 0, …, N`, each times `1 / j!`,
the factorial a running product. -/
@[step_of Taylm.taylorCoefRange]
def Taylm.step_closedCoef (p k : ℕ) (f : Taylm.TaylorFunction) (X : Interval 𝕋) (N : ℕ) :
    List (Interval 𝕋) :=
  ((List.range (N + 1)).foldl (fun (acc : List (Interval 𝕋) × 𝕋) (j : ℕ) =>
    let factorial := if j = 0 then acc.2 else mulUp acc.2 (intUp j)
    (acc.1 ++ [Taylm.timesZeroInf (Taylm.step_derivRange p k f X j)
      ⟨divDown one factorial, divUp one factorial⟩], factorial)) ([], one)).1

/-- The interval sum, CORA.cpp's `ScalarInterval + ScalarInterval`. -/
@[step_of Taylm.taylorCoefRange]
def Taylm.step_coefPlus (a b : Interval 𝕋) : Interval 𝕋 :=
  ⟨addDown a.inf b.inf, addUp a.sup b.sup⟩

/-- The square of an interval, CORA.cpp's `square`: the squares of the ends in order, `0` below
where the interval holds `0`. -/
@[step_of Taylm.taylorCoefRange]
def Taylm.step_coefSquare (a : Interval 𝕋) : Interval 𝕋 :=
  if le zero a.inf then ⟨mulDown a.inf a.inf, mulUp a.sup a.sup⟩
  else if le a.sup zero then ⟨mulDown a.sup a.sup, mulUp a.inf a.inf⟩
  else ⟨zero, maximum (mulUp a.inf a.inf) (mulUp a.sup a.sup)⟩

/-- CORA.cpp's `aux_tan`: `t₀` the range of `tan` (`tanh` if `hyperbolic`), then `j tⱼ = vⱼ₋₁` for
`j = 1, …, N` with `v = 1 ± t²` as a series, `+` for `tan` and `-` for `tanh`: `vₘ` is `[m = 0]`
plus the sign times `Σ tᵢ tₘ₋ᵢ`, the middle square and twice each pair `i < m - i`. -/
@[step_of Taylm.taylorCoefRange]
def Taylm.step_tanCoef (p : ℕ) (hyperbolic : Bool) (X : Interval 𝕋) (N : ℕ) :
    List (Interval 𝕋) :=
  let sign : 𝕋 := if hyperbolic then neg one else one
  let two : Interval 𝕋 := ⟨addUp one one, addUp one one⟩
  let t₀ := if hyperbolic then Taylm.step_rangeOf (Interval.tanh p) X
    else ⟨tanDown p X.inf, tanUp p X.sup⟩
  (List.range N).foldl (fun t m =>
    let get := fun i => t.getD i ⟨zero, zero⟩
    -- the square of the middle term, then twice each pair
    let square := if m % 2 = 0 then Taylm.step_coefSquare (get (m / 2)) else ⟨zero, zero⟩
    let pairs := (List.range ((m + 1) / 2)).foldl (fun s i => Taylm.step_coefPlus s
      (Taylm.timesZeroInf (Taylm.timesZeroInf (get i) (get (m - i))) two)) square
    let v := Taylm.step_coefPlus (Taylm.timesZeroInf pairs ⟨sign, sign⟩)
      (if m = 0 then ⟨one, one⟩ else ⟨zero, zero⟩)
    t ++ [Taylm.timesZeroInf v ⟨divDown one (intUp (m + 1)), divUp one (intUp (m + 1))⟩]) [t₀]

/-- The quotient of two intervals, CORA.cpp's `aux_div`: the hull of the four corner quotients. -/
@[step_of Taylm.taylorCoefRange]
def Taylm.step_coefDiv (a b : Interval 𝕋) : Interval 𝕋 :=
  ⟨minimum (minimum (minimum (divDown a.inf b.inf) (divDown a.inf b.sup)) (divDown a.sup b.inf))
      (divDown a.sup b.sup),
    maximum (maximum (maximum (divUp a.inf b.inf) (divUp a.inf b.sup)) (divUp a.sup b.inf))
      (divUp a.sup b.sup)⟩

/-- CORA.cpp's `aux_asin`: `j aⱼ = bⱼ₋₁` with `b = 1 / w` and `w = √g`, `g = 1 - x²` as series in
the shift: `g = [1 - x², -2x, -1]`, `wₘ = (gₘ - Σ_{0<i<m} wᵢ wₘ₋ᵢ) / (2 w₀)`,
`bₘ₋₁ = -(Σ_{0<i<m} wᵢ bₘ₋₁₋ᵢ) / w₀`; `a₀` the range of `asin`. -/
@[step_of Taylm.taylorCoefRange]
def Taylm.step_asinCoef (p k : ℕ) (X : Interval 𝕋) (N : ℕ) : List (Interval 𝕋) :=
  let o : Interval 𝕋 := ⟨zero, zero⟩
  let two : Interval 𝕋 := ⟨addUp one one, addUp one one⟩
  -- the series of `g`, and `w₀`, `b₀`, `a₀`
  let P := Taylm.step_rangePow X 2
  let g₀ : Interval 𝕋 := ⟨subDown one P.sup, subUp one P.inf⟩
  let g := [g₀, Taylm.timesZeroInf X ⟨neg (addUp one one), neg (addUp one one)⟩, ⟨neg one, neg one⟩]
  let w₀ : Interval 𝕋 := ⟨sqrtDownCora p g₀.inf, sqrtUp p g₀.sup⟩
  let b₀ := Taylm.step_coefDiv ⟨one, one⟩ w₀
  let a₀ := Taylm.step_rangeOf (Interval.asin p k) X
  ((List.range N).foldl (fun (acc : List (Interval 𝕋) × List (Interval 𝕋) × List (Interval 𝕋))
      m' =>
    let m := m' + 1
    let w := acc.1
    let b := acc.2.1
    -- `wₘ` from `gₘ` and the products of `w`
    let s := (List.range (m - 1)).foldl (fun s i =>
      let q := Taylm.timesZeroInf (w.getD (i + 1) o) (w.getD (m - (i + 1)) o)
      ⟨subDown s.inf q.sup, subUp s.sup q.inf⟩) (g.getD m o)
    let w' := w ++ [Taylm.step_coefDiv s (Taylm.timesZeroInf w₀ two)]
    -- `bₘ₋₁` from `w` and `b`, from `m = 2` on
    let r := (List.range (m - 1)).foldl (fun r i => Taylm.step_coefPlus r
      (Taylm.timesZeroInf (w'.getD (i + 1) o) (b.getD (m - 1 - (i + 1)) o))) o
    let b' := if 1 < m then b ++ [Taylm.step_coefDiv ⟨neg r.sup, neg r.inf⟩ w₀] else b
    (w', b', acc.2.2 ++ [Taylm.timesZeroInf (b'.getD (m - 1) o)
      ⟨divDown one (intUp m), divUp one (intUp m)⟩])) ([w₀], [b₀], [a₀])).2.2

/-- CORA.cpp's `aux_atan`: `t` the range of `atan`, then `aⱼ = cos(t)ʲ sin(j (t + π/2)) / j` for
`j = 1, …, N`, each range over `t` as CORA.cpp's `Expr` encloses it (`cos(t)¹` is `cos t`, and
`1 · e` is `e`). -/
@[step_of Taylm.taylorCoefRange]
def Taylm.step_atanCoef (p k : ℕ) (X : Interval 𝕋) (N : ℕ) : List (Interval 𝕋) :=
  let t := Taylm.step_rangeOf (Interval.atan p k) X
  let halfPi := half (piBinary64 (𝕋 := 𝕋))
  let shifted : Interval 𝕋 := ⟨addDown t.inf halfPi, addUp t.sup halfPi⟩
  t :: (List.range N).map fun j' =>
    let j := j' + 1
    let C := if j = 1 then Taylm.step_rangeTrig p true t
      else Taylm.step_rangePow (Taylm.step_rangeTrig p true t) j
    let S := Taylm.step_rangeTrig p false
      (if j = 1 then shifted else Taylm.step_rangeScale shifted (intUp j))
    Taylm.timesZeroInf (Taylm.timesZeroInf C S) ⟨divDown one (intUp j), divUp one (intUp j)⟩

/-- CORA.cpp's `aux_sqrt`: the factor `C(1/2, j) j!`, `j!` and the powers `xʲ` of the ends, each a
running product from `1`; the range of `√x / xʲ` from the ends of `X` (increasing at `j = 0`,
decreasing after), times the factor, then times `1 / j!`. -/
@[step_of Taylm.taylorCoefRange]
def Taylm.step_sqrtCoef (p : ℕ) (X : Interval 𝕋) (N : ℕ) : List (Interval 𝕋) :=
  ((List.range (N + 1)).foldl (fun (acc : List (Interval 𝕋) × 𝕋 × 𝕋 × 𝕋 × 𝕋) j =>
    let (a, c, factorial, powLo, powHi) := acc
    -- 2. the factor `C(1/2, j) j!`, the factorial `j!` and the powers `xʲ` of the two ends
    let c' := if j = 0 then c else mulUp c (subUp (half one) (intUp (j - 1)))
    let factorial' := if j = 0 then factorial else mulUp factorial (intUp j)
    let powLo' := if j = 0 then powLo else mulUp powLo X.inf
    let powHi' := if j = 0 then powHi else mulUp powHi X.sup
    -- 3. the range of `√x / xʲ` over `X`
    let range : Interval 𝕋 := if j = 0 then ⟨sqrtDownCora p X.inf, sqrtUp p X.sup⟩
      else ⟨divDown (sqrtDownCora p X.sup) powHi', divUp (sqrtUp p X.inf) powLo'⟩
    -- 4. scaled by the factor, then by `1 / j!`
    let scaled := Taylm.timesZeroInf range ⟨c', c'⟩
    let coef := Taylm.timesZeroInf scaled ⟨divDown one factorial', divUp one factorial'⟩
    (a ++ [coef], c', factorial', powLo', powHi')) ([], one, one, one, one)).1


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The Taylor coefficients of `f` over `X` up to the order `N`, CORA.cpp's
`priv_taylor_coefficients`. -/
def Taylm.taylorCoefRange (p k : ℕ) (f : Taylm.TaylorFunction) (X : Interval 𝕋) (N : ℕ) :
    List (Interval 𝕋) :=
  match f with
  -- 3. the recurrences, for the functions without a closed form of their derivatives
  | .tan => Taylm.step_tanCoef p false X N
  | .tanh => Taylm.step_tanCoef p true X N
  | .asin => Taylm.step_asinCoef p k X N
  -- `acos`: those of `asin` with the sign changed, the range of `acos` first
  | .acos => Taylm.step_rangeOf (Interval.acos p k) X ::
    ((Taylm.step_asinCoef p k X N).map fun a => (⟨neg a.sup, neg a.inf⟩ : Interval 𝕋)).tail
  | .atan => Taylm.step_atanCoef p k X N
  | .sqrt => Taylm.step_sqrtCoef p X N
  -- 1.-2. the ranges of the closed form of the derivatives
  | _ => Taylm.step_closedCoef p k f X N

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
