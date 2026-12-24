module

public import CORALean.ContSet.Interval.Float.Operations.PiRange
public import CORALean.Global.Float.IntRound
public import CORALean.Global.Float.SinCos
public import CORALean.Global.StepOf

@[expose] public section

/-!
# The range of sine and cosine by their peaks

CORA.cpp's `trig_over_peaks`: the values at the ends of the interval, moved to `-1` or `1` where a
minimum or a maximum may lie inside.

## Inputs
* `p` – tuning parameter of the sine and the cosine (ignored at a format with its own)
* `cosine` – the cosine, else the sine
* `a` – the interval

## Output
* the range of the function over `a`
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- CORA.cpp's `priv_has_peak`: whether `[l, h]` may hold a point `off + 2π m`, read as the integers
`⌈(l - off) / 2π⌉ ≤ ⌊(h - off) / 2π⌋`, every quotient the outer one over the enclosures of `off`
and `π`. -/
@[step_of Taylm.rangeTrig]
def Taylm.step_hasPeak (l h : 𝕋) (off : Interval 𝕋) : Bool :=
  let π := Interval.piRange (𝕋 := 𝕋)
  let P : Interval 𝕋 := ⟨addDown π.inf π.inf, addUp π.sup π.sup⟩
  let a := subDown l off.sup
  let b := subUp h off.inf
  if ltStrict zero P.inf then
    (⌈ToRat.toRat (minimum (divDown a P.sup) (divDown a P.inf))⌉
      ≤ ⌊ToRat.toRat (maximum (divUp b P.sup) (divUp b P.inf))⌋ : Bool)
  else true


-- =====================================  MAIN DEFINITION  ====================================== --

/-- CORA.cpp's `priv_trig`: the range of `sin` over `a` (of `cos`, as `sin(x + π/2)`, if `cosine`):
the values at the ends, `-1` where a minimum may lie inside and `1` where a maximum may, a range
as wide as `2π` holding both. -/
def Taylm.rangeTrig (p : ℕ) (cosine : Bool) (a : Interval 𝕋) : Interval 𝕋 :=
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

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
