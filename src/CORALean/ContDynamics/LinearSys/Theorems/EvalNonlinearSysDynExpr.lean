module

public import CORALean.ContDynamics.LinearSys.Operations.NonlinearSysDynExpr
public import CORALean.ContDynamics.NonlinearSys.Definitions.DynExprEval

@[expose] public section

/-!
# The trees of a linear system are its field

The value of the trees at `x` is `A x`: exact.

## Inputs
* `A` – state matrix
* `x` – state
* `u` – input, not read
* `i` – row

## Hypotheses
* none

## Conclusion
* tree has the value of the row of `A x`
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Matrix CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearSys.eval_nonlinearSysDynExpr (A : Mat 𝕋 n n) (x : Vec ℝ n) (u : Vec ℝ m)
    (i : Fin n) : -- --- CONCL ---
    (LinearSys.nonlinearSysDynExpr A i).eval x u = (toRealMat A *ᵥ x) i := by -- --- PROOF ---
  -- the fold adds the products to what is there
  have h : ∀ (l : List (Fin n)) (e : DynExpr 𝕋),
      (l.foldl (fun acc j => DynExpr.add acc (.mul (.const (A i j)) (.x j))) e).eval x u
        = e.eval x u + (l.map fun j => toReal (A i j) * x j).sum := by
    intro l
    induction l with
    | nil => intro e; simp
    | cons j l ih => intro e; rw [List.foldl_cons, ih]; simp [DynExpr.eval, add_assoc]
  rw [LinearSys.nonlinearSysDynExpr, h, ← List.ofFn_eq_map, List.sum_ofFn]
  simp [DynExpr.eval, mulVec, dotProduct, toRealMat]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
