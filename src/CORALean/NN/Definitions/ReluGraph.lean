module

public import CORALean.NN.Definitions.GraphNetFloat

@[expose] public section

/-!
# ReLU networks with skip connections, in floats

CORA.cpp's networks of dense layers with sources and residuals (`NeuralNetwork::source`,
`Layer::residuals`), an acyclic graph with additions: a layer reads one earlier output through its
weights, adds its bias and further earlier outputs through their maps, and then has a ReLU or
nothing. `ReluGraph.network` is the exact network it stands for.
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float


-- ========================================  MAIN TYPE  ========================================= --

/-- A layer with `m` outputs after the outputs `Γ`: the source `src` through `W`, the bias `b`, the
residuals, and whether a ReLU follows. -/
structure ReluGraphLayer (𝕋 : Type) (Γ : List ℕ) (m : ℕ) where
  src : Fin Γ.length
  W : Mat 𝕋 m (Γ.get src)
  b : Vec 𝕋 m
  residuals : List (GraphResidual 𝕋 Γ m)
  relu : Bool

/-- The layers after the outputs `Γ`, the latest first; the last output of dimension `k`. -/
inductive ReluGraph (𝕋 : Type) : List ℕ → ℕ → Type where
  | done {k : ℕ} {Γ : List ℕ} : ReluGraph 𝕋 (k :: Γ) k
  | layer {Γ : List ℕ} {m k : ℕ} (L : ReluGraphLayer 𝕋 Γ m) (rest : ReluGraph 𝕋 (m :: Γ) k) :
      ReluGraph 𝕋 Γ k

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
