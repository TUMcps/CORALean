module

public import CORALean.Global.Float.SoundFloatArithmetic

@[expose] public section

/-!
# Half of a float, from above and from below

`half` is exact, so a machine format has no result for a value whose half is no longer normal: at
binary64 it is NaN, and a set that decays to `0` ends in NaN. `halfUp a` and `halfDown a` are
`half a` wherever that is a number, bit for bit, and the product with `1/2` rounded outward
otherwise. Both branches bound `a / 2`, whatever the comparison answers.

## Inputs
* `a` – float

## Output
* an upper and a lower bound of `a / 2`
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `a / 2` from above: `half a`, or the product `a · 1/2` rounded up where that is NaN. -/
def halfUp (a : 𝕋) : 𝕋 :=
  let h := half a
  if le h h then h else mulUp a (half one)                       -- a NaN is not `≤` itself

/-- `a / 2` from below: `half a`, or the product `a · 1/2` rounded down where that is NaN. -/
def halfDown (a : 𝕋) : 𝕋 :=
  let h := half a
  if le h h then h else mulDown a (half one)

variable [SoundFloatArithmetic 𝕋]

/-- `halfUp a` is at least `a / 2`. -/
theorem le_halfUp (a : 𝕋) : -- --- CONCL ---
    toReal a / 2 ≤ toReal (halfUp a) := by -- --- PROOF ---
  unfold halfUp
  dsimp only
  split_ifs
  · exact (toReal_half a).ge
  · have h := mul_le_mulUp a (half one)
    rw [toReal_half, toReal_one] at h
    linarith

/-- `halfDown a` is at most `a / 2`. -/
theorem halfDown_le (a : 𝕋) : -- --- CONCL ---
    toReal (halfDown a) ≤ toReal a / 2 := by -- --- PROOF ---
  unfold halfDown
  dsimp only
  split_ifs
  · exact (toReal_half a).le
  · have h := mulDown_le_mul a (half one)
    rw [toReal_half, toReal_one] at h
    linarith

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
