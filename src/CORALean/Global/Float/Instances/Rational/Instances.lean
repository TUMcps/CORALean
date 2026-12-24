module

public import CORALean.Global.Float.ExactLe
public import CORALean.Global.Float.Interfaces
public import CORALean.Global.Float.SoundFloatArithmetic
public import Mathlib.Data.Rat.Cast.Lemmas
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# ℚ as a scalar whose operations are exact

`ExactRat` wraps a rational number. Both rounding directions of every operation are the operation of
ℚ, so an algorithm written for a float scalar runs here without rounding, as at ℝ, but computes. The
numbers grow with every operation: it is for few operations, as the differences of time stamps. The
wrapper keeps the order of ℚ apart from the order the float layer derives from `toReal`.
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float


-- ========================================  INSTANCES  ========================================= --

/-- A rational number as a scalar whose operations are exact. -/
structure ExactRat where
  /-- The number. -/
  val : ℚ
  deriving DecidableEq

/-- Every operation is that of ℚ, in both directions. -/
instance : FloatOps ExactRat where
  zero := ⟨0⟩
  one := ⟨1⟩
  neg a := ⟨-a.val⟩
  addUp a b := ⟨a.val + b.val⟩
  addDown a b := ⟨a.val + b.val⟩
  mulUp a b := ⟨a.val * b.val⟩
  mulDown a b := ⟨a.val * b.val⟩
  divUp a b := ⟨a.val / b.val⟩
  divDown a b := ⟨a.val / b.val⟩
  minimum a b := ⟨min a.val b.val⟩
  maximum a b := ⟨max a.val b.val⟩
  le a b := decide (a.val ≤ b.val)
  half a := ⟨a.val / 2⟩
  ltStrict a b := decide (a.val < b.val)

/-- A rational is the real it denotes, and every guarantee is an equality. -/
instance : SoundFloatArithmetic ExactRat where
  toReal a := (a.val : ℝ)
  toReal_neg _ := Rat.cast_neg _
  toReal_zero := Rat.cast_zero
  toReal_one := Rat.cast_one
  add_le_addUp _ _ := (Rat.cast_add _ _).ge
  addDown_le_add _ _ := (Rat.cast_add _ _).le
  mul_le_mulUp _ _ := (Rat.cast_mul _ _).ge
  mulDown_le_mul _ _ := (Rat.cast_mul _ _).le
  div_le_divUp _ _ _ := (Rat.cast_div _ _).ge
  divDown_le_div _ _ _ := (Rat.cast_div _ _).le
  toReal_minimum _ _ := Rat.cast_min _ _
  toReal_maximum _ _ := Rat.cast_max _ _
  toReal_le_of_le h := Rat.cast_le.mpr (of_decide_eq_true h)
  toReal_half a := by show ((a.val / 2 : ℚ) : ℝ) = _; push_cast; rfl
  toReal_lt_of_ltStrict h := Rat.cast_lt.mpr (of_decide_eq_true h)
  le_sqrtUpOverride hf := by cases hf
  sqrtDownOverride_le hf := by cases hf
  elemOverride_exact he := by cases he

/-- Comparisons are those of ℚ. -/
instance : ExactLe ExactRat where
  le a b := decide (a.val ≤ b.val)
  le_iff a b := by
    rw [decide_eq_true_iff]
    exact Rat.cast_le.symm
  withinTol tol a b := decide (|a.val - b.val| ≤ tol.val ∨
    |a.val - b.val| ≤ tol.val * min |a.val| |b.val|)
  withinTol_iff tol a b := by
    rw [decide_eq_true_iff]
    show _ ↔ |(a.val : ℝ) - b.val| ≤ tol.val ∨ |(a.val : ℝ) - b.val| ≤
      tol.val * min |(a.val : ℝ)| |(b.val : ℝ)|
    exact_mod_cast Iff.rfl

/-- The number itself. -/
instance : ToRat ExactRat where
  toRat a := a.val
  toReal_toRat _ := rfl
  isNaN _ := false

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
