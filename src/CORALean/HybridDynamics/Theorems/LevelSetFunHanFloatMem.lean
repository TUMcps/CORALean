module

public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprIsRegularCheckSound
public import CORALean.HybridDynamics.Operations.LevelSetFunHanFloat

@[expose] public section

/-!
# `LevelSet.funHanFloat` holds the values of the constraint

The tree is certified within its domain on the box, so its interval extension holds its value.

## Inputs
* `p` – tuning of the elementary functions
* `f` – tree of the constraint
* `B` – box
* `r` – the range
* `x` – state

## Hypotheses
* `hr` – the range is the one computed
* `hx` – the state lies in the box

## Conclusion
* the value at the state lies between the ends of the range
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem LevelSet.funHanFloat_mem {p : ℕ} {f : DynExpr 𝕋} {B : Interval (Vec 𝕋 n)}
    {r : Interval (Vec 𝕋 1)} (hr : r ∈ LevelSet.funHanFloat p f B) {x : Vec ℝ n}
    (hx : x ∈ B.toSet) : -- --- CONCL ---
    toReal (r.inf 0) ≤ f.eval x (Fin.elim0 : Vec ℝ 0) ∧
      f.eval x (Fin.elim0 : Vec ℝ 0) ≤ toReal (r.sup 0) := by -- --- PROOF ---
  simp only [LevelSet.funHanFloat, Interval.materialise_eq, Option.mem_def,
    Option.ite_none_right_eq_some, Option.some.injEq] at hr
  obtain ⟨hreg, rfl⟩ := hr
  exact Interval.mem_vec_iff.mp (DynExpr.encloseFloat_mem_of_isInDomain
    (DynExpr.isRegularCheck_sound hreg).1 hx
    (show (Fin.elim0 : Vec ℝ 0) ∈ _ from fun i => i.elim0)) 0

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
