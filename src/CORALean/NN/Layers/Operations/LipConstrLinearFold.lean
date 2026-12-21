module

public import CORALean.NN.Layers.Operations.LinearFolded

@[expose] public section

/-!
# The Lipschitz-constrained linear layer the oracle runs

CORA's `nnLipConstrLinearLayer` as CORA.cpp folds it: each row of `W` and entry of `b` divided by
`max(1, ‖W i‖₁ / λ)`, rounded up. The divisor and the quotients are rounded, so the exact
`N W`, `N b` are bracketed and the gap enclosed (`Layer.linearFolded`).

## Inputs
* `W` – weight matrix
* `b` – bias
* `lam` – Lipschitz bound

## Output
* layer `s ↦ N (W s + b)` enclosed
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open ContSet ContSetLike Plus Mtimes Float Float.FloatOps

variable {𝕋 : Type} [Float.FloatOps 𝕋] [Float.SoundFloatArithmetic 𝕋]
  {S : ℕ → Type} [∀ n, ContSetLike (S n) (Vec ℝ n)] [∀ n, Plus (S n) (Vec ℝ n)]
  [Mtimes (Mat 𝕋) S] [Float.IntervalOuter S 𝕋] [Float.OfInterval S 𝕋]
  [Float.AddError S 𝕋] {n m k c : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def Layer.lipConstrLinearFold (W : Mat 𝕋 m n) (b : Vec 𝕋 m) (lam : 𝕋) : Layer S n m :=
  let norm : Vec 𝕋 m := fun i =>                    -- the divisor, rounded up
    maximum (divUp (sumUp fun j => absolute (W i j)) lam) one
  let lower : Vec 𝕋 m := fun i =>                   -- and down
    maximum (divDown (sumDown fun j => absolute (W i j)) lam) one
  let lo : Fin m → 𝕋 → 𝕋 := fun i a => minimum (divDown a (lower i)) (divDown a (norm i))
  let hi : Fin m → 𝕋 → 𝕋 := fun i a => maximum (divUp a (lower i)) (divUp a (norm i))
  Layer.linearFolded (fun i j => divUp (W i j) (norm i)) (fun i => divUp (b i) (norm i))
    ⟨fun i j => lo i (W i j), fun i j => hi i (W i j)⟩
    ⟨fun i => lo i (b i), fun i => hi i (b i)⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
