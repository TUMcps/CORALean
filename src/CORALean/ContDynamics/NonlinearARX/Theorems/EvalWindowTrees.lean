module

public import CORALean.ContDynamics.NonlinearARX.NonlinearARX
public import CORALean.ContDynamics.NonlinearARX.Operations.WindowTrees
public import CORALean.ContDynamics.NonlinearSys.Definitions.DynExprEval

@[expose] public section

/-!
# The trees of the window step the windows of a run

Along a run whose next output is the value of the trees `f`, the next window is the value of
`windowTrees f` at the window: exact.

## Inputs
* `f` – trees of the next output
* `y` – outputs of the run
* `v` – inputs of every step
* `k` – start of the window
* `s` – coordinate of the window

## Hypotheses
* `hy` – outputs follow the trees

## Conclusion
* next window is the value of the trees
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {q m p : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem NonlinearARX.eval_windowTrees (f : Fin q → DynExpr 𝕋) {y : ℕ → Vec ℝ q}
    {v : ℕ → Vec ℝ m} (hy : ∀ k i, y (k + p) i = (f i).eval (NonlinearARX.stack p y k) (v k))
    (k : ℕ) (s : Fin (p * q)) : -- --- CONCL ---
    NonlinearARX.stack p y (k + 1) s
      = (NonlinearARX.windowTrees f s).eval (NonlinearARX.stack p y k) (v k) := by -- --- PROOF ---
  have hs := (finProdFinEquiv.symm s).1.isLt
  unfold NonlinearARX.windowTrees
  split_ifs with h
  · -- a block that moves up
    have e : s.val + q = (finProdFinEquiv ((⟨(finProdFinEquiv.symm s).1.val + 1, h⟩ : Fin p),
        (finProdFinEquiv.symm s).2)).val := by
      conv_lhs => rw [← Equiv.apply_symm_apply finProdFinEquiv s]
      simp only [finProdFinEquiv_apply_val]; ring
    have hlt : s.val + q < p * q := e ▸ Fin.isLt _
    simp only [DynExpr.eval, dif_pos hlt]
    have e' : (⟨s.val + q, hlt⟩ : Fin (p * q)) = _ := Fin.ext e
    rw [e']
    simp only [NonlinearARX.stack, Equiv.symm_apply_apply]
    congr 1; omega
  · -- the new output
    rw [← hy]
    simp only [NonlinearARX.stack]
    congr 1; omega

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
