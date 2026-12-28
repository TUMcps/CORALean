module

public import CORALean.NN.Definitions.WeightNetworkFloat
public import CORALean.NN.Definitions.WeightNetwork
public import CORALean.NN.Definitions.WeightLayerEnclosesFloat

@[expose] public section

/-!
# A float network stands for a real one
`WeightNetwork.Encloses R N N'`: the two networks have the same layers, each float layer standing
for the real one (`WeightLayer.Encloses R`).
-/

-- Authors:       Claude Sonnet 5.5, Claude Sonnet 5.6
-- Written:       26-October-2026
-- Last update:   28-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- ========================================  MAIN TYPE  ========================================= --

/-- Layer by layer, the real network is enclosed by the float one. -/
inductive WeightNetwork.Encloses (R : (Interval 𝕋 → Interval 𝕋) → (ℝ → ℝ) → Prop) :
    ∀ {n m : ℕ}, WeightNetwork 𝕋 n m → CORALean.WeightNetwork ℝ n m → Prop where
  | nil {n : ℕ} : Encloses R (.nil : WeightNetwork 𝕋 n n) .nil
  | cons {n m k : ℕ} {L : WeightLayer 𝕋 n m} {L' : CORALean.WeightLayer ℝ n m}
      {rest : WeightNetwork 𝕋 m k} {rest' : CORALean.WeightNetwork ℝ m k}
      (hL : L.Encloses R L') (h : Encloses R rest rest') :
      Encloses R (.cons L rest) (.cons L' rest')

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
