module

public import CORALean.NN.Definitions.SetBasedNetEnclosesSharing

@[expose] public section

/-!
# How a run encloses the network

CORA.cpp's nets of limited size: the input dimensions with a generator (`num_init_gens`) and the
layers' error slots (`num_approx_err`) are the first ones in the check, and for a set that stays
open chosen by its own scores. Any choice is sound.
-/

-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float


-- ========================================  MAIN TYPE  ========================================= --

/-- The enclosures of a run. -/
structure SetBasedNet.Enclosures (𝕋 : Type) [FloatOps 𝕋] (n k : ℕ) where
  /-- The input dimensions with a generator in the check. -/
  gens : List (Fin n)
  /-- The zonotope of the outputs of an input zonotope in the check. -/
  enclose : Zonotope (Vec 𝕋 n) → Zonotope (Vec 𝕋 k)
  /-- The input dimensions with a generator in an open box, from its center and radii. -/
  openGens : Vector 𝕋 n → Vector 𝕋 n → List (Fin n)
  /-- The zonotope of the outputs of an open box and of its children, from the box's center. -/
  openEnclose : Vector 𝕋 n → Zonotope (Vec 𝕋 n) → Zonotope (Vec 𝕋 k)

/-- Whether all of them enclose `f`, sharing the input's weights. -/
def SetBasedNet.Enclosures.Encloses {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n k : ℕ}
    (E : SetBasedNet.Enclosures 𝕋 n k) (f : Vec ℝ n → Vec ℝ k) : Prop :=
  SetBasedNet.EnclosesSharing E.enclose f ∧
    ∀ x, SetBasedNet.EnclosesSharing (E.openEnclose x) f

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
