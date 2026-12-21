module

public import CORALean.ContDynamics.NonlinearSys.Operations.DynExprDiff
public import CORALean.ContDynamics.NonlinearSys.Definitions.DynExprIsSmooth

@[expose] public section

/-!
# The derivative of a tree of the fragment is in the fragment

`DynExpr.diff` maps the proved fragment (`DynExpr.IsSmooth`) into itself: the rules build their
results from the operands, their derivatives, `0`, `1`, a constant, sin, cos, exp of an operand
and the power `k - 1 ≥ 0` of a power `k ≥ 1`, whose coefficients `j ≤ k - 1` are exact when those
`j ≤ k` are. So the second derivatives the model's Hessian boxes evaluate are in it too.

## Inputs
* `e` – the tree
* `v` – the variable

## Hypotheses
* `he` – the tree lies in the fragment

## Conclusion
* its derivative lies in the fragment
-/

-- Authors:       Claude Opus 5.5
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float DynExprDiff

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- `step_add` keeps the fragment. -/
private theorem aux_add {a b : DynExpr 𝕋} (ha : a.IsSmooth n m) (hb : b.IsSmooth n m) :
    (step_add a b).IsSmooth n m := by
  unfold step_add
  split <;> first | assumption | exact ⟨ha, hb⟩

/-- `step_sub` keeps the fragment. -/
private theorem aux_sub {a b : DynExpr 𝕋} (ha : a.IsSmooth n m) (hb : b.IsSmooth n m) :
    (step_sub a b).IsSmooth n m := by
  unfold step_sub
  split <;> first | assumption | exact ⟨ha, hb⟩

/-- `step_mul` keeps the fragment. -/
private theorem aux_mul {a b : DynExpr 𝕋} (ha : a.IsSmooth n m) (hb : b.IsSmooth n m) :
    (step_mul a b).IsSmooth n m := by
  unfold step_mul
  split <;> trivial


-- =======================================  MAIN THEOREM  ======================================= --

theorem DynExpr.IsSmooth.diff {e : DynExpr 𝕋} (he : e.IsSmooth n m) (v : ℕ) : -- --- CONCL ---
    (e.diff n v).IsSmooth n m := by -- --- PROOF ---
  induction e with
  | zero | one | const _ => trivial
  | x i => by_cases h : i = v <;> simp [DynExpr.diff, h, DynExpr.IsSmooth]
  | u j => by_cases h : n + j = v <;> simp [DynExpr.diff, h, DynExpr.IsSmooth]
  | add a b iha ihb => exact aux_add (iha he.1) (ihb he.2)
  | sub a b iha ihb => exact aux_sub (iha he.1) (ihb he.2)
  | mul a b iha ihb =>
    exact aux_add (aux_mul (iha he.1) he.2) (aux_mul he.1 (ihb he.2))
  | neg a iha => exact iha he
  | sin a iha => exact aux_mul he (iha he)
  | cos a iha => exact aux_mul he (iha he)
  | exp a iha => exact aux_mul he (iha he.2)
  | pow a k iha =>
    obtain ⟨hk, hj, ha⟩ := he
    simp only [DynExpr.diff]
    split
    · trivial
    · refine aux_mul (aux_mul trivial ⟨by omega, fun j hj' => hj j (by omega), ha⟩) (iha ha)
  | div _ _ | sqrt _ | log _ | tan _ | atan _ => exact he.elim

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
