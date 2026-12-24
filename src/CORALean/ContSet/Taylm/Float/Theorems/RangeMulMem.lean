module

public import CORALean.ContSet.Interval.Real.Theorems.MulBetweenCorners
public import CORALean.ContSet.Taylm.Float.Definitions.Basic
public import CORALean.ContSet.Taylm.Float.Operations.RangeMul

@[expose] public section

/-!
# The product of two ranges holds the products

Rounding outward at every corner keeps the product of any two points.

## Inputs
* `a` – an interval
* `b` – another one
* `x` – a point of `a`
* `y` – a point of `b`

## Hypotheses
* `hx` – `x` lies in `a`
* `hy` – `y` lies in `b`

## Conclusion
* `x y` lies in the range
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =======================================  MAIN THEOREM  ======================================= --

theorem Taylm.rangeMul_mem {a b : Interval 𝕋} {x y : ℝ} (hx : Taylm.IsInRange a x)
    (hy : Taylm.IsInRange b y) : -- --- CONCL ---
    Taylm.IsInRange (Taylm.rangeMul a b) (x * y) := by -- --- PROOF ---
  -- the product lies between the corners
  have hc := Real.Interval.mul_between_corners hx.1 hx.2 hy.1 hy.2
  simp only [Real.Interval.mulLo, Real.Interval.mulHi] at hc
  simp only [Taylm.IsInRange, Taylm.rangeMul, toReal_minimum, toReal_maximum]
  exact ⟨le_trans (min_le_min (min_le_min (mulDown_le_mul _ _) (mulDown_le_mul _ _))
      (min_le_min (mulDown_le_mul _ _) (mulDown_le_mul _ _))) hc.1,
    hc.2.trans (max_le_max (max_le_max (mul_le_mulUp _ _) (mul_le_mulUp _ _))
      (max_le_max (mul_le_mulUp _ _) (mul_le_mulUp _ _)))⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
