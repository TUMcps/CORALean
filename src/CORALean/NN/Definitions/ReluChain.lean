module

public import CORALean.Global.Tensor

@[expose] public section

/-!
# A ReLU network whose lines have free slopes

CORA.cpp's `ZonoNet` of linear layers and ReLUs as a chain, over a scalar `S`: ℝ, or a float. A ReLU
layer encloses each neuron that crosses zero by a line whose slope is a parameter of the pass, and
leaves the neurons of `pass` as they are: values carried on for a later layer
(`Float.ReluLayer`).
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- ========================================  MAIN TYPE  ========================================= --

/-- A ReLU network: the identity, a linear layer, or a ReLU on the neurons not in `pass`. -/
inductive ReluChain (S : Type) : ℕ → ℕ → Type where
  | nil {n : ℕ} : ReluChain S n n
  | linear {n m k : ℕ} (W : Mat S m n) (b : Vec S m) (rest : ReluChain S m k) : ReluChain S n k
  | relu {n k : ℕ} (pass : Fin n → Bool) (rest : ReluChain S n k) : ReluChain S n k

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
