module

public import CORALean.ContDynamics.NonlinearSys.Definitions.DynExprEval
public import CORALean.ContDynamics.NonlinearSys.Operations.DynExprParts
public import Mathlib.Algebra.MvPolynomial.Eval

@[expose] public section

/-!
# Two expressions whose numbers differ by at most a tolerance

What it means that two dynamics are the same up to the tolerance `t`: both are one expression, its
numbers off by at most `t`, absolutely or relative to the smaller magnitude. Either they are the
same polynomial up to its coefficients, a missing one zero, in the states, the inputs and parts of
the two expressions that agree the same way; or they are one operation on operands that do. At `t =
0` they are the same function.

## Inputs
* `n` – number of states
* `m` – number of inputs
* `t` – the tolerance

## Output
* the relation of the expressions that agree up to the tolerance
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- ========================================  MAIN TYPE  ========================================= --

/-- One expression on both sides, its numbers off by at most `t`. -/
inductive DynExpr.IsWithin (n m : ℕ) (t : ℝ) : DynExpr 𝕋 → DynExpr 𝕋 → Prop
  /-- Both are a polynomial, `p` and `q`, in the states, the inputs and parts that agree one by one,
  and the coefficients of every monomial agree. -/
  | polynomial {f g : DynExpr 𝕋} {k : ℕ} (A B : Fin k → DynExpr 𝕋)
      (p q : MvPolynomial (Fin (n + m + k)) ℝ)
      (parts : ∀ i, (A i ∈ f.parts ∨ A i ∈ g.parts) ∧ (B i ∈ f.parts ∨ B i ∈ g.parts))
      (within : ∀ i, IsWithin n m t (A i) (B i))
      (hf : ∀ (x : Vec ℝ n) (u : Vec ℝ m), f.eval x u =
        MvPolynomial.eval (Fin.append (Fin.append x u) fun i => (A i).eval x u) p)
      (hg : ∀ (x : Vec ℝ n) (u : Vec ℝ m), g.eval x u =
        MvPolynomial.eval (Fin.append (Fin.append x u) fun i => (B i).eval x u) q)
      (near : ∀ e, |p.coeff e - q.coeff e| ≤ t ∨
        |p.coeff e - q.coeff e| ≤ t * min |p.coeff e| |q.coeff e|) :
      IsWithin n m t f g
  /-- One operation on one operand. -/
  | one {a c : DynExpr 𝕋} (o : DynExpr 𝕋 → DynExpr 𝕋)
      (ho : o ∈ [.neg, .sin, .cos, .exp, .sqrt, .log, .tan, .atan]) (h : IsWithin n m t a c) :
      IsWithin n m t (o a) (o c)
  /-- One operation on two operands. -/
  | two {a b c d : DynExpr 𝕋} (o : DynExpr 𝕋 → DynExpr 𝕋 → DynExpr 𝕋)
      (ho : o ∈ [.add, .sub, .mul, .div]) (h : IsWithin n m t a c) (h' : IsWithin n m t b d) :
      IsWithin n m t (o a b) (o c d)
  /-- One power. -/
  | pow {a c : DynExpr 𝕋} (k : ℤ) (h : IsWithin n m t a c) : IsWithin n m t (.pow a k) (.pow c k)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
