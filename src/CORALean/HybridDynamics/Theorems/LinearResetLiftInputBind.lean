module

public import CORALean.HybridDynamics.Operations.LinearResetLiftInput
public import Mathlib.Data.Matrix.Mul

@[expose] public section

/-!
# `LinearReset.liftInput` restricted to the bound coordinates is the old input matrix

For injective binds, the lifted input term at the state `stateBind j` is the old input term at `j`
of the bound inputs: with `LinearReset.lift_bind` for the matrix and the offset, the exactness
statement for CORA's `lift` of a reset with inputs.

## Inputs
* `B` – input matrix
* `stateBind` – state index map
* `inputBind` – input index map
* `u` – input of the larger space
* `j` – bound coordinate

## Hypotheses
* `hstate` – state index map injective
* `hinput` – input index map injective

## Conclusion
* lifted input term at a bound coordinate is the old one
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Matrix Scalar

variable {𝕋 : Type} [Scalar 𝕋] [ExactScalar 𝕋] {n m N M : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearReset.liftInput_bind (B : Mat 𝕋 n m) (stateBind : Fin n → Fin N)
    (inputBind : Fin m → Fin M) (hstate : Function.Injective stateBind)
    (hinput : Function.Injective inputBind) (u : Vec ℝ M) (j : Fin n) : -- --- CONCL ---
    (toRealMat (LinearReset.liftInput B N M stateBind inputBind) *ᵥ u) (stateBind j) =
      (toRealMat B *ᵥ (fun l => u (inputBind l))) j := by -- --- PROOF ---
  -- the source of a bound coordinate is its own index, since the bind is injective
  have hsrc : ∀ {a b : ℕ} (bind : Fin a → Fin b), Function.Injective bind → ∀ l : Fin a,
      (List.finRange a).find? (fun j => bind j = bind l) = some l := by
    intro a b bind hinj l
    rcases h : (List.finRange a).find? (fun j => bind j = bind l) with _ | l'
    · exact absurd (List.find?_eq_none.1 h l (List.mem_finRange l)) (by simp)
    · have h2 := List.find?_some h
      rw [hinj (of_decide_eq_true h2)]
  -- off the range of `inputBind` there is no source
  have hnone : ∀ k : Fin M, k ∉ Set.range inputBind →
      (List.finRange m).find? (fun j => inputBind j = k) = none := by
    intro k hk
    exact List.find?_eq_none.2 fun l _ => by simpa using fun h => hk ⟨l, h⟩
  simp only [mulVec, dotProduct, toRealMat_apply, LinearReset.liftInput, of_apply,
    hsrc stateBind hstate]
  -- the sum over `Fin M` is the sum over the injective image of `Fin m`
  symm
  refine Fintype.sum_of_injective inputBind hinput _ _ ?_ ?_
  · intro k hk
    simp [hnone k hk, ExactScalar.toReal_zero]
  · intro l
    simp [hsrc inputBind hinput]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
