module

public import CORALean.ContDynamics.NonlinearSys.Definitions.DynExprWithin

@[expose] public section

/-!
# Expressions that agree without a tolerance are the same function

Without a tolerance the coefficients are equal, and so are the operands.

## Inputs
* `f` – the first expression
* `g` – the second expression
* `x` – state of the system
* `u` – input of the system

## Hypotheses
* `h` – the two agree up to the tolerance zero

## Conclusion
* their values at every point are equal
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem DynExpr.eval_eq_of_within {f g : DynExpr 𝕋} (h : f.IsWithin n m 0 g) (x : Vec ℝ n)
    (u : Vec ℝ m) : -- --- CONCL ---
    f.eval x u = g.eval x u := by -- --- PROOF ---
  induction h with
  | polynomial A B p q _ _ hf hg near ih =>
    -- the same coefficients
    have hpq : p = q := MvPolynomial.ext p q fun e => by
      have := near e
      rw [zero_mul, or_self, abs_nonpos_iff, sub_eq_zero] at this
      exact this
    rw [hf x u, hg x u, hpq]
    simp only [ih]
  | one o ho _ ih =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [DynExpr.eval, ih]
  | two o ho _ _ ih ih' =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl <;> simp only [DynExpr.eval, ih, ih']
  | pow k _ ih => simp only [DynExpr.eval, ih]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
