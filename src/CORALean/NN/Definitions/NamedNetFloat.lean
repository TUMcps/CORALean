module

public import CORALean.NN.Layers.Definitions.GuardedName
public import CORALean.NN.Definitions.GraphNetFloat
public import CORALean.NN.Layers.Definitions.ActivationName

@[expose] public section

/-!
# Graph networks with activations by name

CORA.cpp's networks with sources and residuals as `GraphNet`, but with every activation given by
its name, so that the exact network follows from the data (`NamedNet.network`) and no hypothesis
ties the two. The product of the halves is `[a; b] ↦ [a ⊙ b; 0]`.
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float


-- ========================================  MAIN TYPE  ========================================= --

/-- The activation of a layer: a function per neuron by name, or the product of the halves. -/
inductive NamedAct : ℕ → Type where
  | elementwise {m : ℕ} (f : Fin m → ActivationName) : NamedAct m
  | product (n : ℕ) : NamedAct (n + n)
  | guarded {m : ℕ} (f : Fin m → GuardedName) : NamedAct m

/-- A layer with `m` outputs after the outputs `Γ`: the source `src` through `W`, the bias `b`,
the residuals, and the activation. -/
structure NamedLayer (𝕋 : Type) (Γ : List ℕ) (m : ℕ) where
  src : Fin Γ.length
  W : Mat 𝕋 m (Γ.get src)
  b : Vec 𝕋 m
  residuals : List (GraphResidual 𝕋 Γ m)
  act : NamedAct m

/-- The layers after the outputs `Γ`, the latest first; the last output of dimension `k`. -/
inductive NamedNet (𝕋 : Type) : List ℕ → ℕ → Type where
  | done {k : ℕ} {Γ : List ℕ} : NamedNet 𝕋 (k :: Γ) k
  | layer {Γ : List ℕ} {m k : ℕ} (L : NamedLayer 𝕋 Γ m) (rest : NamedNet 𝕋 (m :: Γ) k) :
      NamedNet 𝕋 Γ k

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
