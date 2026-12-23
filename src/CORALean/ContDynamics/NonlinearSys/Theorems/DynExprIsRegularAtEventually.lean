module

public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprIsRegularAtContDiffAt

@[expose] public section

/-!
# The points at which a tree is smooth are open

A partial operation is smooth where a strict condition on its argument holds, and the argument is
continuous there.

## Inputs
* `e` – the tree
* `z` – state and input

## Hypotheses
* `h` – the tree is smooth at the point

## Conclusion
* it is smooth at every point near it
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic Filter Topology

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem DynExpr.IsRegularAt.eventually {e : DynExpr 𝕋} {z : Vec ℝ n × Vec ℝ m}
    (h : e.IsRegularAt z.1 z.2) : -- --- CONCL ---
    ∀ᶠ y in 𝓝 z, e.IsRegularAt y.1 y.2 := by -- --- PROOF ---
  -- the value of a smooth subtree is continuous at the point
  have hc : ∀ {a : DynExpr 𝕋}, a.IsRegularAt z.1 z.2 →
      ContinuousAt (fun y : Vec ℝ n × Vec ℝ m => a.eval y.1 y.2) z :=
    fun h => (h.contDiffAt (k := 1)).continuousAt
  induction e with
  -- leaves hold everywhere, total operations where their operands do
  | zero | one | const _ => exact Eventually.of_forall fun _ => trivial
  | x i => exact Eventually.of_forall fun _ => h
  | u j => exact Eventually.of_forall fun _ => h
  | add a b iha ihb => exact (iha h.1).and (ihb h.2)
  | sub a b iha ihb => exact (iha h.1).and (ihb h.2)
  | mul a b iha ihb => exact (iha h.1).and (ihb h.2)
  | neg a iha => exact iha h
  | sin a iha => exact iha h
  | cos a iha => exact iha h
  | exp a iha => exact iha h
  | atan a iha => exact iha h
  -- the partial operations: a strict condition on a continuous value stays nearby
  | div a b iha ihb =>
    exact (iha h.1).and ((ihb h.2.1).and ((hc h.2.1).eventually_ne h.2.2))
  | sqrt a iha =>
    exact (iha h.1).and ((continuousAt_const.eventually_lt (hc h.1) h.2.1).and
      (Eventually.of_forall fun _ => h.2.2))
  | log a iha => exact (iha h.1).and (continuousAt_const.eventually_lt (hc h.1) h.2)
  | tan a iha =>
    exact (iha h.1).and ((Real.continuous_cos.continuousAt.comp (hc h.1)).eventually_ne h.2)
  | pow a k iha =>
    refine (iha h.1).and (Eventually.and ?_ (Eventually.of_forall fun _ => h.2.2))
    by_cases hk : 0 ≤ k
    · exact Eventually.of_forall fun _ => Or.inl hk
    · exact ((hc h.1).eventually_ne (h.2.1.resolve_left hk)).mono fun _ hy => Or.inr hy

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
