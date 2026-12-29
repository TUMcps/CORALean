module

public import CORALean.DiscrDynamics.Road.Operations.ConvertInteractionMatrix

@[expose] public section

/-!
# The interaction matrix holds every block entry at its place

The entry of state `i` and input `u` of the follower and state `j` and input `v` of the leader of
`Road.convertInteractionMatrix` is the block entry `(u, v, i, j)`.

## Inputs
* `𝕋` – type of the entries
* `Uf` – number of inputs of the follower
* `Ul` – number of inputs of the leader
* `Nf` – number of states of the follower
* `Nl` – number of states of the leader
* `blocks` – one entry per input and state pair
* `u` – input of the follower
* `v` – input of the leader
* `i` – state of the follower
* `j` – state of the leader

## Hypotheses
* none

## Conclusion
* the matrix entry is the block entry
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- =======================================  MAIN THEOREM  ======================================= --

theorem Road.convertInteractionMatrix_entry {𝕋 : Type} {Uf Ul Nf Nl : ℕ}
    (blocks : Fin Uf → Fin Ul → Fin Nf → Fin Nl → 𝕋) (u : Fin Uf) (v : Fin Ul) (i : Fin Nf)
    (j : Fin Nl) : -- --- CONCL ---
    Road.convertInteractionMatrix blocks (finProdFinEquiv (i, u)) (finProdFinEquiv (j, v)) =
      blocks u v i j := by -- --- PROOF ---
  have h : ∀ {m n : ℕ} (a : Fin m) (b : Fin n), (finProdFinEquiv (a, b)).divNat = a ∧
      (finProdFinEquiv (a, b)).modNat = b := fun a b =>
    Prod.ext_iff.1 (finProdFinEquiv.symm_apply_apply (a, b))
  unfold Road.convertInteractionMatrix
  rw [(h i u).1, (h i u).2, (h j v).1, (h j v).2]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
