module

public import CORALean.NN.Definitions.SetBasedNetEnclosesSharingRows
public import CORALean.NN.Definitions.SetBasedNetSplit

@[expose] public section

/-!
# How a run encloses the network and splits its boxes

CORA.cpp's nets of limited size: the input dimensions with a generator (`num_init_gens`) and the
layers' error slots (`num_approx_err`) are the first ones in the check, and for a set that stays
open chosen by its own scores. Any choice is sound, and so is any split of an open box.

The rows on an open box's factors (CORA's `num_relu_constraints`) hold at the weights of every
input of the box. A box remembers sides of split neurons: its enclosures need to hold only at the
inputs of the box on these sides, and a side's row only at the inputs on that side.
-/

-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float


-- ========================================  MAIN TYPE  ========================================= --

/-- The enclosures of a run. -/
structure SetBasedNet.Enclosures (𝕋 : Type) [FloatOps 𝕋] (n k : ℕ) where
  /-- The input dimensions with a generator in the check. -/
  gens : List (Fin n)
  /-- The zonotope of the outputs of an input zonotope in the check, on the sides remembered. -/
  enclose : List SetBasedNet.Side → Zonotope (Vec 𝕋 n) → Zonotope (Vec 𝕋 k)
  /-- The input dimensions with a generator in an open box, from its center and radii. -/
  openGens : Vector 𝕋 n → Vector 𝕋 n → List (Fin n)
  /-- The zonotope of the outputs of an open box and of its children, from the box's center, on the
  sides remembered. -/
  openEnclose : Vector 𝕋 n → List SetBasedNet.Side → Zonotope (Vec 𝕋 n) → Zonotope (Vec 𝕋 k)
  /-- Rows `a β ≤ e` over the factors of an open box's output set, from the batch's number, the
  position among its open boxes, the box's center, the sides remembered and its input set. -/
  openRows : ℕ → ℕ → Vector 𝕋 n → List SetBasedNet.Side → Zonotope (Vec 𝕋 n) → List (Array 𝕋 × 𝕋)
  /-- The row `a β ≤ e` of a side over the same factors, from the same. -/
  sideRow : Vector 𝕋 n → List SetBasedNet.Side → Zonotope (Vec 𝕋 n) → SetBasedNet.Side →
    Array 𝕋 × 𝕋
  /-- The splits of an open box. -/
  splits : SetBasedNet.SplitChoice 𝕋 n k

/-- Whether all of them enclose `f` where the sides remembered hold (`H`), sharing the input's
weights, the rows hold at these, those of sides `τ` where they hold, and one side of a neuron holds
at any input. The splits need nothing. -/
def SetBasedNet.Enclosures.Encloses {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n k : ℕ}
    (E : SetBasedNet.Enclosures 𝕋 n k) (H : SetBasedNet.Side → Vec ℝ n → Prop)
    (f : Vec ℝ n → Vec ℝ k) : Prop :=
  (∀ σ, SetBasedNet.EnclosesSharing (fun z => ∀ a ∈ σ, H a z) (E.enclose σ) f) ∧
    (∀ l i z, H (l, i, false) z ∨ H (l, i, true) z) ∧
    ∀ i j x σ τ, SetBasedNet.EnclosesSharingRows (fun z => ∀ a ∈ σ ++ τ, H a z) (E.openEnclose x σ)
      (fun X => E.openRows i j x σ X ++ τ.map (E.sideRow x σ X)) f

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
