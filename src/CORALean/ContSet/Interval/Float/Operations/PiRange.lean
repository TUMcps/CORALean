module

public import CORALean.ContSet.Interval.Float.Interval
public import CORALean.Global.Float.SoundFloatArithmetic
public import CORALean.Global.StepOf

@[expose] public section

/-!
# An enclosure of `π` around binary64's

`[lo, hi]` with `lo ≤ π ≤ hi`: twice binary64's `π / 2 = Σ 2⁻ʲ`, the sums rounded down and up, and
`3 · 2⁻⁵⁴` more above, since the double lies `1.22 · 10⁻¹⁶` below `π`. At round-to-nearest the
addend is below half a unit in the last place: both ends are the double `π` of CORA.cpp
(`piBinary64`), so an algorithm that takes this interval keeps CORA.cpp's numbers and is sound at a
guaranteed format (`Interval.piRange_mem`).

## Inputs
* none

## Output
* interval with `π` between its ends
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The bits of binary64's `π / 2`, summed by `add` from the smallest to the largest. -/
@[step_of Interval.piRange]
def Interval.step_halfPi (add : 𝕋 → 𝕋 → 𝕋) : 𝕋 :=
  [0, 1, 4, 7, 12, 13, 14, 15, 16, 17, 19, 20, 22, 24, 26, 30, 34, 39, 41, 42, 44,
    48, 49].foldr (fun j s => add (half^[j] (one : 𝕋)) s) zero


-- =====================================  MAIN DEFINITION  ====================================== --

def Interval.piRange : Interval 𝕋 :=
  let hi := Interval.step_halfPi (𝕋 := 𝕋) addUp
  let lo := Interval.step_halfPi (𝕋 := 𝕋) addDown
  ⟨addDown lo lo, addUp (addUp hi hi) (addUp (half^[53] one) (half^[54] one))⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
