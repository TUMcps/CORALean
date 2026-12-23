module

public import CORALean.Global.Float.Exp
public import CORALean.Global.Float.Log
public import CORALean.Global.Float.LogDownPos
public import CORALean.Global.StepOf

@[expose] public section

/-!
# A softmax's upper line on the inputs of its exponentials

CORA.cpp's `priv_softmax_line`, one row: `1 / s`, `s = ∑ₜ Wₜ exp dₜ + b`, `W, b ≥ 0`, is at most
`o - ∑ₜ g Wₜ eₜ dₜ`. With `y = -log s`, `1 / s = exp y ≤ a + c y` on `[-log u, -log l]` for a slope
`c ≥ 0` (the chord's) and the larger end offset `a`; and `y` is below its tangent at the middle
`d⁰` of the arguments' bounds, `log s` being convex in `d`. `e = exp d⁰`, `S = ∑ W e + b`,
`g = c / S`, `o = a - c (log S - (∑ₜ Wₜ eₜ d⁰ₜ) / S)` plus CORA.cpp's margins; the last term is the
slopes' rounding at the largest arguments, zero at round to nearest, where this is CORA.cpp's
order.

## Inputs
* `k` – the exponential's reduction depth
* `p` – the logarithm's bisection steps
* `w₁` – the chord's margin factor (CORA.cpp's `16 eps`)
* `w₂` – the tangent's margin factor (CORA.cpp's `4 (n + 4) eps`)
* `W` – the row of weights, not negative
* `b` – the bias, not negative
* `l` – lower bound of the sum
* `u` – upper bound of the sum
* `ld` – lower bounds of the exponentials' arguments
* `ud` – upper bounds of the exponentials' arguments

## Output
* `(o, g, e)`, none where `l` or `S` is not certified positive
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float Float.FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The chord's slope of `exp` on `[-log u, -log l]`, `1 / l` on a point, clamped at zero. -/
@[step_of softmaxUpperLine]
def step_softmaxChord (k p : ℕ) (w₁ l u : 𝕋) : 𝕋 :=
  let width := subUp (neg (logUp k p l)) (neg (logUp k p u))
  let phi := divUp one l
  maximum (if ltStrict (mulUp (maximum (absolute phi) one) w₁) width
    then divUp (subUp phi (divUp one u)) width else phi) zero

/-- The larger of `1 / u - c y` and `1 / l - c y` at the two ends `y`, plus the margin
`(1 / l + c (|y₁| + |y₂|)) w₁`, rounded up. -/
@[step_of softmaxUpperLine]
def step_softmaxChordOffset (k p : ℕ) (w₁ l u c : 𝕋) : 𝕋 :=
  let y₁ := neg (logUp k p u)
  let y₂ := neg (logUp k p l)
  addUp (maximum (subUp (divUp one u) (mulDown c y₁)) (subUp (divUp one l) (mulDown c y₂)))
    (mulUp (addUp (divUp one l) (mulUp c (addUp (absolute y₁) (absolute y₂)))) w₁)

/-- The middle of the arguments' bounds. -/
@[step_of softmaxUpperLine]
def step_softmaxMiddle (ld ud : Vec 𝕋 n) : Vec 𝕋 n := fun t => half (addDown (ld t) (ud t))

/-- `(∑ₜ Wₜ eₜ d⁰ₜ) / S`, rounded up over both ends of `e` and of `S`. -/
@[step_of softmaxUpperLine]
def step_softmaxShift (W eD eU d₀ : Vec 𝕋 n) (sD sU : 𝕋) : 𝕋 :=
  let N := dotUp W fun t => maximum (mulUp (eD t) (d₀ t)) (mulUp (eU t) (d₀ t))
  maximum (divUp N sD) (divUp N sU)

/-- The rounding of the slopes `g Wₜ eₜ` below `c Wₜ exp d⁰ₜ / S` at the largest arguments. -/
@[step_of softmaxUpperLine]
def step_softmaxGap (W eD eU ld ud : Vec 𝕋 n) (c g sD : 𝕋) : 𝕋 :=
  dotUp W fun t => mulUp (subUp (mulUp (divUp c sD) (eU t)) (mulDown g (eD t)))
    (maximum (absolute (ld t)) (absolute (ud t)))


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The offset, the scale of the slopes and the exponentials at the middle. -/
def softmaxUpperLine (k p : ℕ) (w₁ w₂ : 𝕋) (W : Vec 𝕋 n) (b l u : 𝕋) (ld ud : Vec 𝕋 n) :
    Option (𝕋 × 𝕋 × Vec 𝕋 n) :=
  let u := maximum u l
  let c := step_softmaxChord k p w₁ l u
  let a := step_softmaxChordOffset k p w₁ l u c
  -- the sum at the middle, from below and above
  let d₀ := step_softmaxMiddle ld ud
  let eD : Vec 𝕋 n := fun t => expDown k (d₀ t)
  let eU : Vec 𝕋 n := fun t => expUp k (d₀ t)
  let sD := addDown (dotDown W eD) b
  let sU := addUp (dotUp W eU) b
  if ltStrict zero l && ltStrict zero sD then
    let y := logDownPos k p sD
    let shift := step_softmaxShift W eD eU d₀ sD sU
    let reach := divUp (dotUp W fun t => mulUp (eU t) (half (subUp (ud t) (ld t)))) sD
    let margin := mulUp (mulUp c (addUp (addUp (addUp (absolute y) (absolute shift)) reach) one)) w₂
    let g := maximum (divDown c sU) zero
    some (addUp (addUp (subUp a (mulDown c (subDown y shift))) margin)
      (step_softmaxGap W eD eU ld ud c g sD), g, eD)
  else none

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
