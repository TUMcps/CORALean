module

public import CORALean.ContSet.Interval.Float.Operations.Acos
public import CORALean.ContSet.Interval.Float.Operations.Asin
public import CORALean.ContSet.Interval.Float.Operations.Atan
public import CORALean.ContSet.Interval.Float.Operations.Basic
public import CORALean.ContSet.Interval.Float.Operations.PiRange
public import CORALean.ContSet.Taylm.Float.Definitions.TaylorFunction
public import CORALean.ContSet.Taylm.Float.Operations.Basic
public import CORALean.ContSet.Taylm.Float.Operations.TimesZeroInf
public import CORALean.Global.Float.IntRound
public import CORALean.Global.Float.LogDownPos
public import CORALean.Global.Float.SinCos
public import CORALean.Global.Float.SqrtDownCora
public import CORALean.Global.Float.Tan
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `Taylm.taylorCoefRange`

The Taylor coefficients `aₖ = f⁽ᵏ⁾(x) / k!`, `k = 0, …, N`, of an elementary function `f` for every
`x` of an interval `X`, in the order of CORA.cpp's `priv_taylor_coefficients`: for a closed form of
the derivatives (`sin`, `cos`, `exp`, `log`, `sinh`, `cosh`, `1 / x`) its range over `X`, times `1
/ k!`; for `tan`, `tanh`, `asin`, `acos`, `atan` and `sqrt` its recurrences. `π` is
    `Interval.piRange`, and
every constant and running product an interval: at round-to-nearest their ends agree and the
numbers are CORA.cpp's, bit for bit; at a guaranteed format the intervals hold the coefficients
(`Taylm.taylorCoefRange_mem`).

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
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- An integer between two floats. -/
@[step_of Taylm.taylorCoefRange]
def Taylm.step_int (j : ℤ) : Interval 𝕋 := ⟨intDown j, intUp j⟩


/-- `1 / I` for an integer from `1` on that lies in `I`; `[0, 1]` where `I` is not certified
positive. -/
@[step_of Taylm.taylorCoefRange]
def Taylm.step_recip (I : Interval 𝕋) : Interval 𝕋 :=
  if ltStrict zero I.inf then ⟨divDown one I.sup, divUp one I.inf⟩ else ⟨zero, one⟩


/-- CORA.cpp's `priv_has_peak`: whether `[l, h]` may hold a point `off + 2π m`, read as the integers
`⌈(l - off) / 2π⌉ ≤ ⌊(h - off) / 2π⌋`, every quotient the outer one over the enclosures of `off`
and `π`. -/
@[step_of Taylm.taylorCoefRange]
def Taylm.step_hasPeak (l h : 𝕋) (off : Interval 𝕋) : Bool :=
  let π := Interval.piRange (𝕋 := 𝕋)
  let P : Interval 𝕋 := ⟨addDown π.inf π.inf, addUp π.sup π.sup⟩
  let a := subDown l off.sup
  let b := subUp h off.inf
  if ltStrict zero P.inf then
    (⌈ToRat.toRat (minimum (divDown a P.sup) (divDown a P.inf))⌉
      ≤ ⌊ToRat.toRat (maximum (divUp b P.sup) (divUp b P.inf))⌋ : Bool)
  else true


/-- CORA.cpp's `priv_trig`: the range of `sin` over `a` (of `cos`, as `sin(x + π/2)`, if `cosine`):
the values at the ends, `-1` where a minimum may lie inside and `1` where a maximum may, a range
as wide as `2π` holding both. -/
@[step_of Taylm.taylorCoefRange]
def Taylm.step_rangeTrig (p : ℕ) (cosine : Bool) (a : Interval 𝕋) : Interval 𝕋 :=
  let π := Interval.piRange (𝕋 := 𝕋)
  let quarter : Interval 𝕋 := ⟨half π.inf, half π.sup⟩
  -- 1. the ranges that hold a maximum, and those that hold a minimum
  let phase : Interval 𝕋 := if cosine then quarter else ⟨zero, zero⟩
  let l := addDown a.inf phase.inf
  let h := addUp a.sup phase.sup
  let wide := le (addUp π.inf π.inf) (subDown h l)
  let top := wide || Taylm.step_hasPeak l h quarter
  let bottom := wide || Taylm.step_hasPeak l h ⟨neg quarter.sup, neg quarter.inf⟩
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
corner products, the first two compared, then the last two, then the two results. A number is a
range with equal ends, for which CORA.cpp's `Range * s` gives the same numbers. -/
@[step_of Taylm.taylorCoefRange]
def Taylm.step_rangeMul (a b : Interval 𝕋) : Interval 𝕋 :=
  ⟨minimum (minimum (mulDown a.inf b.inf) (mulDown a.inf b.sup))
      (minimum (mulDown a.sup b.inf) (mulDown a.sup b.sup)),
    maximum (maximum (mulUp a.inf b.inf) (mulUp a.inf b.sup))
      (maximum (mulUp a.sup b.inf) (mulUp a.sup b.sup))⟩


/-- CORA.cpp's `priv_power` at `j ≥ 1`: `x ^ j` by repeated squaring, the result taking the base at
every set bit (the first time as it is), the base squared while bits remain, every product a
range; the first argument bounds the passes. -/
@[step_of Taylm.taylorCoefRange]
def Taylm.step_powSquare : ℕ → Option (Interval 𝕋) → Interval 𝕋 → ℕ → Option (Interval 𝕋)
  | 0, r, _, _ => r
  | fuel + 1, r, b, j =>
    if j = 0 then r
    else
      let r' := if j % 2 = 1 then some ((r.map fun r => Taylm.step_rangeMul r b).getD b) else r
      let b' := if 1 < j then Taylm.step_rangeMul b b else b
      Taylm.step_powSquare fuel r' b' (j / 2)


/-- CORA.cpp's `priv_pow` at `j ≥ 0`: `1` at `j = 0`, the powers of the ends for an odd `j`, and for
an even one their smaller (`0` where the range may hold `0`) and their larger. -/
@[step_of Taylm.taylorCoefRange]
def Taylm.step_rangePow (a : Interval 𝕋) (j : ℕ) : Interval 𝕋 :=
  let one' : Interval 𝕋 := ⟨one, one⟩
  let lo := (Taylm.step_powSquare j none ⟨a.inf, a.inf⟩ j).getD one'
  let hi := (Taylm.step_powSquare j none ⟨a.sup, a.sup⟩ j).getD one'
  if j = 0 then one'
  else if j % 2 = 1 then ⟨lo.inf, hi.sup⟩
  else ⟨if le zero a.inf || le a.sup zero then minimum lo.inf hi.inf else zero,
    maximum lo.sup hi.sup⟩


/-- The reciprocal range `[1 / hi, 1 / lo]` of a range of one sign; `divDown` and `divUp` bound a
quotient by a positive divisor only, so a negative range goes through its negation. -/
@[step_of Taylm.taylorCoefRange]
def Taylm.step_rangeInv (P : Interval 𝕋) : Interval 𝕋 :=
  if ltStrict zero P.inf then ⟨divDown one P.sup, divUp one P.inf⟩
  else ⟨neg (divUp one (neg P.sup)), neg (divDown one (neg P.inf))⟩


/-- The range is certified to leave `0` out. -/
@[step_of Taylm.taylorCoefRange]
def Taylm.step_isSigned (P : Interval 𝕋) : Bool := ltStrict zero P.inf || ltStrict P.sup zero


/-- CORA.cpp's `priv_pow` at `-j`, `j ≥ 1`: `priv_div` of `1` by the `j`-th power. -/
@[step_of Taylm.taylorCoefRange]
def Taylm.step_rangePowNeg (a : Interval 𝕋) (j : ℕ) : Interval 𝕋 :=
  Taylm.step_rangeMul ⟨one, one⟩ (Taylm.step_rangeInv (Taylm.step_rangePow a j))


/-- The constant `c = (-1)(-2)⋯(-j)` of CORA.cpp's `aux_power(x, j, -1)`, the product taken from the
left: the factor of the derivative `c x^(-1-j)` of `1 / x`. -/
@[step_of Taylm.taylorCoefRange]
def Taylm.step_inverseConst : ℕ → Interval 𝕋
  | 0 => ⟨one, one⟩
  | j + 1 => Taylm.step_rangeMul (Taylm.step_inverseConst j)
    ⟨subDown (neg one) (intUp j), subUp (neg one) (intDown j)⟩


/-- `log` over a positive range: a format's own function, else `logDown` and `logUp` at an end from
`1` on, and through the reciprocal below `1`, where they are coarse. -/
@[step_of Taylm.taylorCoefRange]
def Taylm.step_rangeLog (p k : ℕ) (a : Interval 𝕋) : Interval 𝕋 :=
  match elemOverride (𝕋 := 𝕋) with
  | some e => ⟨e.log a.inf, e.log a.sup⟩
  | none =>
    let r := divDown one a.sup
    ⟨if le one a.inf && Taylm.belowPow p a.inf then logDown p k a.inf else logDownPos p k a.inf,
      if le one r && Taylm.belowPow p r then neg (logDown p k r) else logUp p k a.sup⟩


/-- The range over `X` of the `j`-th derivative of `f`, where CORA.cpp writes it in closed form
(`aux_derivative`): `sin(x + jπ/2)`, `cos(x + jπ/2)`, `exp`, `sinh` or `cosh` by the parity of
`j`, `log` and then `c x^(-j)`, and `c x^(-1-j)` for `1 / x`; `0` for the others. -/
@[step_of Taylm.taylorCoefRange]
def Taylm.step_derivRange (p k : ℕ) (f : Taylm.TaylorFunction) (X : Interval 𝕋) (j : ℕ) :
    Interval 𝕋 :=
  let π := Interval.piRange (𝕋 := 𝕋)
  -- the shift `jπ/2`, `j π` then halved; `x + 0` is `x`
  let shifted : Interval 𝕋 := if j = 0 then X
    else
      let S := Taylm.step_rangeMul (Taylm.step_int j) π
      ⟨addDown X.inf (half S.inf), addUp X.sup (half S.sup)⟩
  match f with
  | .sin => Taylm.step_rangeTrig p false shifted
  | .cos => Taylm.step_rangeTrig p true shifted
  | .exp => ⟨expDown p X.inf, expUp p X.sup⟩
  | .sinh => Taylm.step_rangeOf (if j % 2 = 0 then Interval.sinh p else Interval.cosh p) X
  | .cosh => Taylm.step_rangeOf (if j % 2 = 0 then Interval.cosh p else Interval.sinh p) X
  | .log => if j = 0 then Taylm.step_rangeLog p k X
    else Taylm.step_rangeMul (Taylm.step_rangePowNeg X j) (Taylm.step_inverseConst (j - 1))
  | .inverse => Taylm.step_rangeMul (Taylm.step_rangePowNeg X (j + 1))
    (Taylm.step_inverseConst j)
  | _ => ⟨zero, zero⟩


/-- `j!`, a running product. -/
@[step_of Taylm.taylorCoefRange]
def Taylm.step_factorial : ℕ → Interval 𝕋
  | 0 => ⟨one, one⟩
  | j + 1 => Taylm.step_rangeMul (Taylm.step_factorial j) (Taylm.step_int (j + 1 : ℕ))


/-- CORA.cpp's `aux_closed`: the ranges of the closed form at `j = 0, …, N`, each times `1 / j!`. -/
@[step_of Taylm.taylorCoefRange]
def Taylm.step_closedCoef (p k : ℕ) (f : Taylm.TaylorFunction) (X : Interval 𝕋) (N : ℕ) :
    List (Interval 𝕋) :=
  (List.range (N + 1)).map fun j => Taylm.timesZeroInf (Taylm.step_derivRange p k f X j)
    (Taylm.step_recip (Taylm.step_factorial j))


/-- The interval sum, CORA.cpp's `ScalarInterval + ScalarInterval`. -/
@[step_of Taylm.taylorCoefRange]
def Taylm.step_coefPlus (a b : Interval 𝕋) : Interval 𝕋 :=
  ⟨addDown a.inf b.inf, addUp a.sup b.sup⟩


/-- The square of an interval, CORA.cpp's `square`: the squares of the ends in order, `0` below
where the interval may hold `0`. -/
@[step_of Taylm.taylorCoefRange]
def Taylm.step_coefSquare (a : Interval 𝕋) : Interval 𝕋 :=
  if le zero a.inf then ⟨mulDown a.inf a.inf, mulUp a.sup a.sup⟩
  else if le a.sup zero then ⟨mulDown a.sup a.sup, mulUp a.inf a.inf⟩
  else ⟨zero, maximum (mulUp a.inf a.inf) (mulUp a.sup a.sup)⟩


/-- The coefficient `m` of the square of a series: `Σ tᵢ tₘ₋ᵢ`, the middle square and twice each
pair `i < m - i`. -/
@[step_of Taylm.taylorCoefRange]
def Taylm.step_tanSquare (t : List (Interval 𝕋)) (m : ℕ) : Interval 𝕋 :=
  let two : Interval 𝕋 := ⟨addDown one one, addUp one one⟩
  let get := fun i => t.getD i ⟨zero, zero⟩
  (List.range ((m + 1) / 2)).foldl (fun s i => Taylm.step_coefPlus s
      (Taylm.timesZeroInf (Taylm.timesZeroInf (get i) (get (m - i))) two))
    (if m % 2 = 0 then Taylm.step_coefSquare (get (m / 2)) else ⟨zero, zero⟩)


/-- CORA.cpp's `aux_tan`: `t₀` the range of `tan` (`tanh` if `hyperbolic`), then `j tⱼ = vⱼ₋₁` for
`j = 1, …, N` with `v = 1 ± t²` as a series, `+` for `tan` and `-` for `tanh`. -/
@[step_of Taylm.taylorCoefRange]
def Taylm.step_tanCoef (p : ℕ) (hyperbolic : Bool) (X : Interval 𝕋) (N : ℕ) :
    List (Interval 𝕋) :=
  let sign : 𝕋 := if hyperbolic then neg one else one
  let t₀ : Interval 𝕋 := if hyperbolic then Taylm.step_rangeOf (Interval.tanh p) X
    else if ltStrict zero (cosDown p X.inf) then ⟨tanDown p X.inf, tanUp p X.sup⟩
    else ⟨tanDownNeg p X.inf, tanUpNeg p X.sup⟩
  (List.range N).foldl (fun t m =>
    let v := Taylm.step_coefPlus (Taylm.timesZeroInf (Taylm.step_tanSquare t m) ⟨sign, sign⟩)
      (if m = 0 then ⟨one, one⟩ else ⟨zero, zero⟩)
    t ++ [Taylm.timesZeroInf v (Taylm.step_recip (Taylm.step_int (m + 1 : ℕ)))]) [t₀]


/-- The quotient of two intervals, CORA.cpp's `aux_div`: the hull of the four corner quotients. -/
@[step_of Taylm.taylorCoefRange]
def Taylm.step_coefDiv (a b : Interval 𝕋) : Interval 𝕋 :=
  ⟨minimum (minimum (minimum (divDown a.inf b.inf) (divDown a.inf b.sup)) (divDown a.sup b.inf))
      (divDown a.sup b.sup),
    maximum (maximum (maximum (divUp a.inf b.inf) (divUp a.inf b.sup)) (divUp a.sup b.inf))
      (divUp a.sup b.sup)⟩


/-- `g₀ = 1 - x²` and its root `w₀`, the start of the series of `asin`. -/
@[step_of Taylm.taylorCoefRange]
def Taylm.step_asinRoot (p : ℕ) (X : Interval 𝕋) : Interval 𝕋 × Interval 𝕋 :=
  let P := Taylm.step_rangePow X 2
  let g₀ : Interval 𝕋 := ⟨subDown one P.sup, subUp one P.inf⟩
  (g₀, ⟨sqrtDownCora p g₀.inf, sqrtUp p g₀.sup⟩)


/-- One step of CORA.cpp's `aux_asin`: `wₘ = (gₘ - Σ_{0<i<m} wᵢ wₘ₋ᵢ) / (2 w₀)`, `bₘ₋₁ = -(Σ_{0<i<m}
wᵢ bₘ₋₁₋ᵢ) / w₀` and `aₘ = bₘ₋₁ / m`, appended to the lists of `w`, `b` and `a`. -/
@[step_of Taylm.taylorCoefRange]
def Taylm.step_asinNext (w₀ : Interval 𝕋) (g : List (Interval 𝕋))
    (acc : List (Interval 𝕋) × List (Interval 𝕋) × List (Interval 𝕋)) (m : ℕ) :
    List (Interval 𝕋) × List (Interval 𝕋) × List (Interval 𝕋) :=
  let o : Interval 𝕋 := ⟨zero, zero⟩
  let w := acc.1
  let b := acc.2.1
  -- `wₘ` from `gₘ` and the products of `w`
  let s := (List.range (m - 1)).foldl (fun s i =>
    let q := Taylm.timesZeroInf (w.getD (i + 1) o) (w.getD (m - (i + 1)) o)
    ⟨subDown s.inf q.sup, subUp s.sup q.inf⟩) (g.getD m o)
  let w' := w ++ [Taylm.step_coefDiv s
    (Taylm.timesZeroInf w₀ ⟨addDown one one, addUp one one⟩)]
  -- `bₘ₋₁` from `w` and `b`, from `m = 2` on
  let r := (List.range (m - 1)).foldl (fun r i => Taylm.step_coefPlus r
    (Taylm.timesZeroInf (w'.getD (i + 1) o) (b.getD (m - 1 - (i + 1)) o))) o
  let b' := if 1 < m then b ++ [Taylm.step_coefDiv ⟨neg r.sup, neg r.inf⟩ w₀] else b
  (w', b', acc.2.2 ++ [Taylm.timesZeroInf (b'.getD (m - 1) o)
    (Taylm.step_recip (Taylm.step_int m))])


/-- CORA.cpp's `aux_asin`: `j aⱼ = bⱼ₋₁` with `b = 1 / w` and `w = √g`, `g = 1 - x²` as series in
the shift, `g = [1 - x², -2x, -1]`; `a₀` the range of `asin`. -/
@[step_of Taylm.taylorCoefRange]
def Taylm.step_asinCoef (p k : ℕ) (X : Interval 𝕋) (N : ℕ) : List (Interval 𝕋) :=
  -- the series of `g`, and `w₀`, `b₀`, `a₀`
  let g₀ := (Taylm.step_asinRoot p X).1
  let w₀ := (Taylm.step_asinRoot p X).2
  let g := [g₀, Taylm.timesZeroInf X ⟨neg (addUp one one), neg (addDown one one)⟩,
    ⟨neg one, neg one⟩]
  let b₀ := Taylm.step_coefDiv ⟨one, one⟩ w₀
  let a₀ := Taylm.step_rangeOf (Interval.asin p k) X
  ((List.range N).foldl (fun acc m' => Taylm.step_asinNext w₀ g acc (m' + 1))
    ([w₀], [b₀], [a₀])).2.2


/-- CORA.cpp's `aux_atan`: `t` the range of `atan`, then `aⱼ = cos(t)ʲ sin(j (t + π/2)) / j` for `j
= 1, …, N`, each range over `t` as CORA.cpp's `Expr` encloses it. -/
@[step_of Taylm.taylorCoefRange]
def Taylm.step_atanCoef (p k : ℕ) (X : Interval 𝕋) (N : ℕ) : List (Interval 𝕋) :=
  let t := Taylm.step_rangeOf (Interval.atan p k) X
  let π := Interval.piRange (𝕋 := 𝕋)
  let shifted : Interval 𝕋 := ⟨addDown t.inf (half π.inf), addUp t.sup (half π.sup)⟩
  t :: (List.range N).map fun j' =>
    let j := j' + 1
    let C := if j = 1 then Taylm.step_rangeTrig p true t
      else Taylm.step_rangePow (Taylm.step_rangeTrig p true t) j
    let S := Taylm.step_rangeTrig p false
      (if j = 1 then shifted else Taylm.step_rangeMul shifted (Taylm.step_int j))
    Taylm.timesZeroInf (Taylm.timesZeroInf C S) (Taylm.step_recip (Taylm.step_int j))


/-- The factor `C(1/2, j) j!`, a running product. -/
@[step_of Taylm.taylorCoefRange]
def Taylm.step_sqrtConst : ℕ → Interval 𝕋
  | 0 => ⟨one, one⟩
  | j + 1 => Taylm.step_rangeMul (Taylm.step_sqrtConst j)
    ⟨subDown (half one) (intUp j), subUp (half one) (intDown j)⟩


/-- `xʲ`, a running product. -/
@[step_of Taylm.taylorCoefRange]
def Taylm.step_powRun (x : 𝕋) : ℕ → Interval 𝕋
  | 0 => ⟨one, one⟩
  | j + 1 => Taylm.step_rangeMul (Taylm.step_powRun x j) ⟨x, x⟩


/-- CORA.cpp's `aux_sqrt`: the range of `√x / xʲ` from the ends of `X` (increasing at `j = 0`,
decreasing after), times `C(1/2, j) j!`, then times `1 / j!`. -/
@[step_of Taylm.taylorCoefRange]
def Taylm.step_sqrtCoef (p : ℕ) (X : Interval 𝕋) (N : ℕ) : List (Interval 𝕋) :=
  (List.range (N + 1)).map fun j =>
    -- 3. the range of `√x / xʲ` over `X`
    let range : Interval 𝕋 := if j = 0 then ⟨sqrtDownCora p X.inf, sqrtUp p X.sup⟩
      else ⟨divDown (sqrtDownCora p X.sup) (Taylm.step_powRun X.sup j).sup,
        divUp (sqrtUp p X.inf) (Taylm.step_powRun X.inf j).inf⟩
    -- 4. scaled by the factor, then by `1 / j!`
    Taylm.timesZeroInf (Taylm.timesZeroInf range (Taylm.step_sqrtConst j))
      (Taylm.step_recip (Taylm.step_factorial j))


/-- Certifies that `f` is smooth on `X` and that the bounds above hold: divisors of one sign, the
tuning of `exp` large enough, no pole of `tan` (a width below `π`, a cosine of one sign at both
ends). -/
@[step_of Taylm.taylorCoefRange]
def Taylm.step_isDomain (p : ℕ) (f : Taylm.TaylorFunction) (X : Interval 𝕋) (N : ℕ) : Bool :=
  match f with
  | .exp | .tanh => Taylm.belowPow p X.sup
  | .sinh | .cosh => Taylm.belowPow p X.sup && Taylm.belowPow p (neg X.inf)
  | .log | .inverse => (f matches .inverse || ltStrict zero X.inf) &&
    (List.range (N + 1)).all fun j => Taylm.step_isSigned (Taylm.step_rangePow X (j + 1))
  | .sqrt => ltStrict zero X.inf &&
    (List.range (N + 1)).all fun j => ltStrict zero (Taylm.step_powRun X.inf j).inf
  | .asin | .acos => ltStrict (neg one) X.inf && ltStrict X.sup one &&
    ltStrict zero (Taylm.step_asinRoot p X).2.inf &&
    ltStrict zero (Taylm.timesZeroInf (Taylm.step_asinRoot p X).2
      ⟨addDown one one, addUp one one⟩).inf
  | .tan => ltStrict (subUp X.sup X.inf) (Interval.piRange (𝕋 := 𝕋)).inf &&
    (ltStrict zero (cosDown p X.inf) && ltStrict zero (cosDown p X.sup) ||
      ltStrict (cosUp p X.inf) zero && ltStrict (cosUp p X.sup) zero)
  | .sin | .cos | .atan => true


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The Taylor coefficients of `f` over `X` up to the order `N`, CORA.cpp's
`priv_taylor_coefficients`; `none` where `f` is not certified smooth on `X`. -/
def Taylm.taylorCoefRange (p k : ℕ) (f : Taylm.TaylorFunction) (X : Interval 𝕋) (N : ℕ) :
    Option (List (Interval 𝕋)) :=
  if !Taylm.step_isDomain p f X N then none
  else some <| match f with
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
