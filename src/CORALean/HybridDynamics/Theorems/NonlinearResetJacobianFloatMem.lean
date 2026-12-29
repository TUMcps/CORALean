module

public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprDiffHasDerivAt
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprEncloseFloatMemOfIsInDomain
public import CORALean.HybridDynamics.Operations.NonlinearResetJacobianFloat

@[expose] public section

/-!
# The boxes of the Jacobians of a nonlinear reset hold its partial derivatives

At every point of the boxes where a tree of the reset is smooth, the partial derivative of that
component in a state or an input exists and lies in the box of its entry of the Jacobian.

## Inputs
* `p` – order of the enclosures of the elementary functions
* `f` – trees of the reset
* `X` – box of the states
* `U` – box of the inputs
* `x` – point
* `u` – input point
* `i` – row
* `v` – column

## Hypotheses
* `hx` – the point is in the box of the states
* `hu` – the input is in the box of the inputs
* `he` – the `i`-th tree is smooth at the point
* `hd` – the derivative tree is within the domains of its functions on the boxes

## Conclusion
* the partial derivative of the `i`-th component in the `v`-th variable lies in the box
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m q : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

/-- An entry of the Jacobian holds the partial derivative of its component. -/
theorem NonlinearReset.jacobianFloat_mem (p : ℕ) (f : Fin q → DynExpr 𝕋)
    (X : Interval (Vec 𝕋 n)) (U : Interval (Vec 𝕋 m)) (x : Vec ℝ n) (u : Vec ℝ m) (i : Fin q)
    (v : Fin (n + m)) (hx : x ∈ X.toSet) (hu : u ∈ U.toSet) (he : (f i).IsRegularAt x u)
    (hd : ((f i).diff n v).IsInDomain p X U) : -- --- CONCL ---
    ∃ d : ℝ,
      HasDerivAt
        (fun s : ℝ => (f i).eval (x + s • fun a => (Pi.single v 1 : Fin (n + m) → ℝ) (a.castAdd m))
          (u + s • fun b => (Pi.single v 1 : Fin (n + m) → ℝ) (b.natAdd n))) d 0 ∧
      (fun _ => d : Vec ℝ 1) ∈ (NonlinearReset.jacobianFloat p f X U i v).toSet
    := by -- --- PROOF ---
  -- the direction of the `v`-th variable, split into states and inputs
  let e : Fin (n + m) → ℝ := Pi.single v 1
  have hv : Fin.append (fun a => e (Fin.castAdd m a)) (fun b => e (Fin.natAdd n b)) = e :=
    Fin.append_castAdd_natAdd
  -- the derivative along the line in that direction
  have h := DynExpr.hasDerivAt_eval_line (e := f i) (x := x) (u := u)
    (dx := fun a => e (Fin.castAdd m a)) (du := fun b => e (Fin.natAdd n b)) (t := 0)
    (by simpa using he)
  -- only the `v`-th partial derivative stays, and the enclosure holds it
  refine ⟨((f i).diff n v).eval x u, h.congr_deriv ?_,
    DynExpr.encloseFloat_mem_of_isInDomain hd hx hu⟩
  rw [hv]
  simp [e, Pi.single_apply]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
