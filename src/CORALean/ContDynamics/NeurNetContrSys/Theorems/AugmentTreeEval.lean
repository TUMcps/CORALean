module

public import CORALean.ContDynamics.NeurNetContrSys.Operations.AugmentNonlin
public import CORALean.ContDynamics.NeurNetContrSys.Operations.AugmentTree
public import CORALean.ContDynamics.NonlinearSys.Definitions.DynExprEval

@[expose] public section

/-!
# The augmented trees denote the augmented system

Where the plant's field is the value of the trees `f`, the field of `augmentNonlin` is the value
of `augmentTree f`: node by node, a state reads the first `n` coordinates, an input of the network
the ones after them, an external input its own coordinate, and a variable the plant does not have
is zero in both.

## Inputs
* `M` – plant input dimension
* `sys` – closed-loop system
* `f` – trees of the plant's components

## Hypotheses
* `hf` – the plant's field is the trees' value

## Conclusion
* the augmented field is the augmented trees' value
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}
  {S : ℕ → Type} [∀ n, ContSetLike (S n) (Vec ℝ n)]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A tree of the plant has the value of its augmented tree. -/
private theorem aux_eval {m M : ℕ} (hm : m ≤ M) (z : Vec ℝ (n + m)) (e : Vec ℝ (M - m))
    (t : DynExpr 𝕋) : -- --- CONCL ---
    (step_augmentTree n m t).eval z e = t.eval (fun i => z (Fin.castAdd m i))
      (joinInput hm (fun j => z (Fin.natAdd n j)) e) := by -- --- PROOF ---
  induction t with
  | x i =>
    by_cases hi : i < n
    · simp only [step_augmentTree, if_pos hi, DynExpr.eval, dif_pos hi,
        dif_pos (Nat.lt_add_right m hi)]
      rfl
    · simp [step_augmentTree, DynExpr.eval, hi]
  | u j =>
    -- an input the network drives is a state, the others keep their place
    by_cases hj : j < m
    · have h1 : n + j < n + m := by omega
      have h2 : j < M := by omega
      simp only [step_augmentTree, if_pos hj, DynExpr.eval, dif_pos h1, dif_pos h2, joinInput,
        dif_pos hj]
      rfl
    · by_cases hM : j < M
      · have h1 : j - m < M - m := by omega
        simp only [step_augmentTree, if_neg hj, DynExpr.eval, dif_pos h1, dif_pos hM, joinInput,
          dif_neg hj]
      · have h1 : ¬ j - m < M - m := by omega
        simp only [step_augmentTree, if_neg hj, DynExpr.eval, dif_neg h1, dif_neg hM]
  | _ => simp_all [step_augmentTree, DynExpr.eval]


-- =======================================  MAIN THEOREM  ======================================= --

theorem NeurNetContrSys.augmentTree_eval {M : ℕ} (sys : NeurNetContrSys (NonlinearSys n M) S n)
    {f : Fin n → DynExpr 𝕋}
    (hf : ∀ x u, sys.plant.f x u = fun i => (f i).eval x u) : -- --- CONCL ---
    ∀ z e, sys.augmentNonlin.f z e =
      fun i => (NeurNetContrSys.augmentTree f sys.m i).eval z e := by -- --- PROOF ---
  intro z e
  funext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · have hi : (Fin.castAdd sys.m i).val < n := i.isLt
    simp only [NeurNetContrSys.augmentNonlin, Fin.append_left, hf, NeurNetContrSys.augmentTree,
      dif_pos hi]
    exact (aux_eval sys.hm z e (f i)).symm
  · have hj : ¬ (Fin.natAdd n j).val < n := by simp
    simp only [NeurNetContrSys.augmentNonlin, Fin.append_right, NeurNetContrSys.augmentTree,
      dif_neg hj, DynExpr.eval]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
