module

public import CORALean.ContDynamics.NonlinearARX.Operations.StateSpaceTrees
public import CORALean.ContDynamics.NonlinearARX.Theorems.EvalWindowTrees
public import CORALean.ContDynamics.NonlinearSys.Definitions.DynExprEval
public import CORALean.ContDynamics.NonlinearSys.Operations.DynExprSubst

@[expose] public section

/-!
# The state-space form with the past inputs follows the model

`Exact.` The window of the outputs and that of the inputs, moved on by one step, are the trees of
the form at the two windows and the input of the step.

## Inputs
* `f` – the trees of the next output
* `y` – the outputs
* `u` – the inputs
* `k` – start of the windows

## Hypotheses
* `hy` – the outputs follow the model

## Conclusion
* the windows one step later are the values of the trees
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {q m p : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A tree with trees put in for its variables has its value where they have those of the
variables. -/
private theorem aux_eval_subst {n m n' m' : ℕ} {gx gu : ℕ → DynExpr 𝕋} {x : Vec ℝ n}
    {u : Vec ℝ m} {z : Vec ℝ n'} {v : Vec ℝ m'}
    (hx : ∀ i, (gx i).eval z v = (DynExpr.x (𝕋 := 𝕋) i).eval x u)
    (hu : ∀ j, (gu j).eval z v = (DynExpr.u (𝕋 := 𝕋) j).eval x u)
    (e : DynExpr 𝕋) : -- --- CONCL ---
    (e.subst gx gu).eval z v = e.eval x u := by -- --- PROOF ---
  induction e with
  | x i => exact hx i
  | u j => exact hu j
  | _ => simp_all [DynExpr.subst, DynExpr.eval]


-- =======================================  MAIN THEOREM  ======================================= --

theorem NonlinearARX.eval_stateSpaceTrees (f : Fin q → DynExpr 𝕋) {y : ℕ → Vec ℝ q}
    {u : ℕ → Vec ℝ m} {k : ℕ} (hy : ∀ i, y (k + p) i
      = (f i).eval (NonlinearARX.stack p y k) (NonlinearARX.stack (p + 1) u k)) : -- --- CONCL ---
    Fin.append (NonlinearARX.stack p y (k + 1)) (NonlinearARX.stack p u (k + 1))
      = fun s => (NonlinearARX.stateSpaceTrees (p := p) m f s).eval
          (Fin.append (NonlinearARX.stack p y k) (NonlinearARX.stack p u k))
          (u (k + p)) := by -- --- PROOF ---
  set z := Fin.append (NonlinearARX.stack p y k) (NonlinearARX.stack p u k) with hz
  -- 1. the block of an entry of a window
  have hdiv : ∀ {d r : ℕ} (s : Fin (r * d)), (finProdFinEquiv.symm s).1.val = s.val / d
      ∧ (finProdFinEquiv.symm s).2.val = s.val % d := fun s => ⟨rfl, rfl⟩
  -- 2. an input of the window of `p + 1` is a state of the form, or the input of the step
  have hpast : ∀ j, (if j < p * m then DynExpr.x (p * q + j) else DynExpr.u (j - p * m) :
      DynExpr 𝕋).eval z (u (k + p))
        = (DynExpr.u (𝕋 := 𝕋) j).eval (n := p * q) (NonlinearARX.stack p y k)
            (NonlinearARX.stack (p + 1) u k) := by
    intro j
    by_cases hj : j < p * m
    · have h1 : p * q + j < p * q + p * m := by omega
      have h2 : j < (p + 1) * m := by rw [Nat.succ_mul]; omega
      rw [if_pos hj]
      simp only [DynExpr.eval, dif_pos h1, dif_pos h2]
      have e : (⟨p * q + j, h1⟩ : Fin (p * q + p * m)) = Fin.natAdd (p * q) ⟨j, hj⟩ := rfl
      rw [e, hz, Fin.append_right]
      rfl
    · rw [if_neg hj]
      by_cases h2 : j < (p + 1) * m
      · have h3 : j - p * m < m := by rw [Nat.succ_mul] at h2; omega
        simp only [DynExpr.eval, dif_pos h2, dif_pos h3, NonlinearARX.stack]
        -- its block is the last one
        have hm : 0 < m := by omega
        have e1 : j / m = p := by
          apply Nat.div_eq_of_lt_le <;> [omega; exact h2]
        have e2 : j % m = j - p * m := by
          have := Nat.div_add_mod j m
          rw [e1, Nat.mul_comm] at this
          omega
        have h4 := hdiv (r := p + 1) ⟨j, h2⟩
        rw [h4.1]
        simp only [e1]
        congr 1
        exact Fin.ext (by rw [h4.2]; exact e2.symm)
      · -- no variable of the tree
        have h3 : ¬ j - p * m < m := by rw [Nat.succ_mul] at h2; omega
        simp only [DynExpr.eval, dif_neg h2, dif_neg h3]
  funext s
  induction s using Fin.addCases with
  | left r =>
    -- 3. the window of the outputs
    rw [Fin.append_left, NonlinearARX.eval_windowTrees f k hy r]
    simp only [NonlinearARX.stateSpaceTrees, Fin.addCases_left]
    refine (aux_eval_subst (fun i => ?_) hpast _).symm
    by_cases hi : i < p * q
    · have h1 : i < p * q + p * m := by omega
      rw [if_pos hi]
      simp only [DynExpr.eval, dif_pos hi, dif_pos h1]
      have e : (⟨i, h1⟩ : Fin (p * q + p * m)) = Fin.castAdd (p * m) ⟨i, hi⟩ := rfl
      rw [e, hz, Fin.append_left]
    · rw [if_neg hi]
      simp only [DynExpr.eval, dif_neg hi]
  | right j =>
    -- 4. the window of the inputs
    rw [Fin.append_right]
    simp only [NonlinearARX.stateSpaceTrees, Fin.addCases_right]
    rw [hpast (j.val + m)]
    have h2 : j.val + m < (p + 1) * m := by rw [Nat.succ_mul]; have := j.isLt; omega
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · exact absurd j.isLt (by simp [h])
      · exact h
    simp only [DynExpr.eval, dif_pos h2, NonlinearARX.stack]
    have h4 := hdiv (r := p + 1) ⟨j.val + m, h2⟩
    have h5 := hdiv j
    have e1 : (j.val + m) / m = j.val / m + 1 := Nat.add_div_right _ hm
    have e2 : (j.val + m) % m = j.val % m := Nat.add_mod_right _ _
    rw [h4.1, h5.1]
    simp only [e1]
    rw [show k + 1 + j.val / m = k + (j.val / m + 1) by omega]
    congr 1
    exact Fin.ext (by rw [h4.2, h5.2]; exact e2.symm)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
