module

public import CORALean.Global.Float.AtanhDownCapped
public import CORALean.Global.Float.SqrtDownCora
public import CORALean.Global.StepOf
public import CORALean.NN.Layers.Definitions.LineJacobian
public import CORALean.NN.Operations.Basic

@[expose] public section

/-!
# The derivatives of the sigmoid's secant line, on floats

`secantLineJacobian` on brackets, every operation rounded outward; a comparison that the brackets
leave open takes the hull of both cases. At round-to-nearest every bracket is a point, CORA.cpp's
`aux_sigmoid_jacobian` at the slope of `priv_sigmoid_slope`.

## Inputs
* `k` – the precision of the elementary functions
* `w` – the rounding's share
* `l` – the lower bound
* `u` – the upper bound

## Output
* the brackets of the derivatives
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float Float.FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The stationary points `X = 2 artanh √(1 - 4 m)` and `-X`, each clipped into `[l, u]`. Where the
root is not certified below one, `X` is not bounded and its clipped value ends at a bound. -/
@[step_of secantLineJacobianFloat]
def step_clippedPoints (k : ℕ) (m : Bracket 𝕋) (l u : 𝕋) : Bracket 𝕋 × Bracket 𝕋 :=
  let r := (Bracket.point one - ((m + m) + (m + m))).max (.point zero)
  -- 1. `X` from below and from above
  let a := atanhDownCapped k (sqrtDownCora k r.lo)
  let s := sqrtUp k r.hi
  let b := atanhUp 64 k s
  let X : Bracket 𝕋 := ⟨addDown a a,
    if ltStrict zero (subDown one s) then addUp b b else maximum (absolute l) (absolute u)⟩
  -- 2. clipped
  let clip := fun x : Bracket 𝕋 => (x.max (.point l)).min (.point u)
  (clip X, clip (-X))

/-- The derivative of `σ(x) - m x` in an end `e` at the chosen point `x`: `d` is `σ'(e)` and `m'`
the slope's derivative. -/
@[step_of secantLineJacobianFloat]
def step_moved (m d m' x : Bracket 𝕋) (e : 𝕋) : Bracket 𝕋 :=
  Bracket.pick (Bracket.both (x.isLe (.point e)) ((Bracket.point e).isLe x)) (d - m)
    (.point zero) - x * m'


-- =====================================  MAIN DEFINITION  ====================================== --

def secantLineJacobianFloat (k : ℕ) (w l u : 𝕋) : LineJacobian (Bracket 𝕋) :=
  let L := Bracket.point l
  let U := Bracket.point u
  let zero := Bracket.point (FloatOps.zero : 𝕋)
  let one := Bracket.point (FloatOps.one : 𝕋)
  -- 1. the sigmoid at the ends (`s`) and one less it (`t`), and its derivatives there
  let tl := (-L).sigmoid k
  let su := U.sigmoid k
  let sl := one - tl
  let tu := one - su
  let dl := sl * (one - sl)
  let du := su * tu
  -- 2. the slope, the secant's clamped into the derivative's bracket, and its derivatives
  let low := sl * tu
  let high := su * tl
  let width := U - L
  let secant := (su - sl).quot width
  let m := low.max (high.min secant)
  let above := Bracket.both ((secant.isLe high).map not) ((high.isLe low).map not)
  let inside := low.isLe secant
  let ml := Bracket.pick above (-(su * dl)) (.pick inside ((m - dl).quot width) (tu * dl))
  let mu := Bracket.pick above (tl * du) (.pick inside ((du - m).quot width) (-(sl * du)))
  -- 3. where `σ(x) - m x` is largest and where it is least
  let g := fun x : Bracket 𝕋 => x.sigmoid k - m * x
  let p := step_clippedPoints k m l u
  let top := Bracket.pick (((g p.1).isLe (sl - m * L)).map not) p.1 L
  let bot := Bracket.pick (((su - m * U).isLe (g p.2)).map not) p.2 U
  -- 4. its derivatives there
  let topL := step_moved m dl ml top l
  let topU := step_moved m du mu top u
  let botL := step_moved m dl ml bot l
  let botU := step_moved m du mu bot u
  -- 5. the rounding's share
  let reach := L.abs.max U.abs
  let left := U.abs.isLe L.abs
  let shareL := ml * reach + Bracket.pick left (m * L.sign) zero
  let shareU := mu * reach + Bracket.pick left zero (m * U.sign)
  { slopeL := ml, slopeU := mu, offsetL := (topL + botL).half, offsetU := (topU + botU).half
    errorL := (topL - botL).half + shareL * .point w
    errorU := (topU - botU).half + shareU * .point w }

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
