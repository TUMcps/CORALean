module

public import CORALean.ContDynamics.NonlinearSys.Definitions.DynExprIsRegularAt
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-!
# A tree is differentiable to every order where it is smooth

Around a point at which every operation of the tree is smooth (`DynExpr.IsRegularAt`), the real
value of the tree is `Cᵏ` for every order `k`, and analytic, in the state and the input together, by
induction on the tree. It says something about a neighborhood of the point, which is what the
Lipschitz bound of the error loop's fixed point needs: the box of a run may reach the domain's end,
never pass it.

## Inputs
* `e` – tree
* `x` – state value
* `u` – input value
* `k` – order

## Hypotheses
* `h` – the tree is smooth at `(x, u)`

## Conclusion
* the tree's value is `Cᵏ` at `(x, u)`
-/

-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   23-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic
open scoped ContDiff

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem DynExpr.IsRegularAt.contDiffAt {e : DynExpr 𝕋} {x : Vec ℝ n} {u : Vec ℝ m}
    (h : e.IsRegularAt x u) {k : ℕ∞ω} : -- --- CONCL ---
    ContDiffAt ℝ k (fun z : Vec ℝ n × Vec ℝ m => e.eval z.1 z.2) (x, u) := by -- --- PROOF ---
  induction e with
  -- 1. a constant, a coordinate
  | zero | one | const _ => exact contDiffAt_const
  | x i =>
    have hi : i < n := h
    simp only [DynExpr.eval, dif_pos hi]
    exact (contDiff_apply ℝ ℝ (⟨i, hi⟩ : Fin n)).contDiffAt.comp (x, u) contDiffAt_fst
  | u j =>
    have hj : j < m := h
    simp only [DynExpr.eval, dif_pos hj]
    exact (contDiff_apply ℝ ℝ (⟨j, hj⟩ : Fin m)).contDiffAt.comp (x, u) contDiffAt_snd
  -- 2. the total operations
  | add a b iha ihb => exact (iha h.1).add (ihb h.2)
  | sub a b iha ihb => exact (iha h.1).sub (ihb h.2)
  | mul a b iha ihb => exact (iha h.1).mul (ihb h.2)
  | neg a iha => exact (iha h).neg
  | sin a iha => exact (iha h).sin
  | cos a iha => exact (iha h).cos
  | exp a iha => exact (iha h).exp
  | atan a iha => exact Real.contDiff_arctan.contDiffAt.comp (x, u) (iha h)
  -- 3. the partial functions, within their domains
  | div a b iha ihb => exact (iha h.1).div (ihb h.2.1) h.2.2
  | sqrt a iha => exact (iha h.1).sqrt h.2.1.ne'
  | log a iha => exact (iha h.1).log h.2.ne'
  | tan a iha => exact (Real.contDiffAt_tan.2 h.2).comp (x, u) (iha h.1)
  | pow a r iha =>
    simp only [DynExpr.eval]
    split
    · exact (iha h.1).pow _
    · exact ((iha h.1).pow _).inv (pow_ne_zero _ (h.2.1.resolve_left ‹_›))

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
