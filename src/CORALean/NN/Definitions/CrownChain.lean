module

public import CORALean.NN.Definitions.CrownNetFloat
public import CORALean.NN.Layers.Definitions.Relaxation

@[expose] public section

/-!
# Chains of layers of every kind for the backward pass

What CROWN's backward pass reads of a network whose layers are ReLUs, smooth functions, products and
softmaxes: per layer the bounds of its inputs and the relaxation that gives its lines there. A layer
carries some entries on as they are, which later layers read (sources and residuals). A product acts
on the last `q + q` entries, the operands, and leaves the products and zeros there. A softmax is
three layers in one, exponentials, their weighted sums and the reciprocals, since its upper line
goes from the reciprocals to the inputs of the exponentials.
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float


-- ========================================  MAIN TYPE  ========================================= --

/-- The exponentials (carried entries `p`, relaxation `R`, bounds `l`, `u`), their sums `W e + b`
and the reciprocals of those (`p'`, `R'`, `l'`, `u'`). The upper line takes `k` squarings of `exp`,
`d` steps of the logarithm and the margins `w₁`, `w₂`. -/
structure SoftmaxLayer (𝕋 : Type) [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] (n m : ℕ) where
  p : Fin n → Bool
  R : Relaxation 𝕋
  l : Vec 𝕋 n
  u : Vec 𝕋 n
  W : Mat 𝕋 m n
  b : Vec 𝕋 m
  p' : Fin m → Bool
  R' : Relaxation 𝕋
  l' : Vec 𝕋 m
  u' : Vec 𝕋 m
  k : ℕ
  d : ℕ
  w₁ : 𝕋
  w₂ : 𝕋

/-- The chain. An activation without a relaxation is a ReLU. A product has the slopes `m` and the
offsets `bl`, `bu` of its operands' line, and the margin `w` of its planes. -/
inductive CrownChain (𝕋 : Type) [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] : ℕ → ℕ → Type where
  | nil {n : ℕ} : CrownChain 𝕋 n n
  | linear {n m k : ℕ} (W : Mat 𝕋 m n) (b : Vec 𝕋 m) (rest : CrownChain 𝕋 m k) : CrownChain 𝕋 n k
  | act {n k : ℕ} (p : Fin n → Bool) (R : Option (Relaxation 𝕋)) (l u : Vec 𝕋 n)
      (rest : CrownChain 𝕋 n k) : CrownChain 𝕋 n k
  | product {c q k : ℕ} (l u : Vec 𝕋 (c + (q + q))) (m bl bu : Vec 𝕋 (q + q)) (w : 𝕋)
      (rest : CrownChain 𝕋 (c + (q + q)) k) : CrownChain 𝕋 (c + (q + q)) k
  | softmax {n m k : ℕ} (S : SoftmaxLayer 𝕋 n m) (rest : CrownChain 𝕋 m k) : CrownChain 𝕋 n k

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
