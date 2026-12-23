module

public import CORALean.NN.Operations.SetBasedNetDropEmpty
public import CORALean.NN.Theorems.ReluLayerSidesEmptySound
public import CORALean.NN.Theorems.ZonotopeContainsAtOfRadii

@[expose] public section

/-!
# Dropping the boxes without an input on their sides is sound

`SetBasedNet.verify` asks of a bounding only that no polytope reached from an input of the box on
its sides is excluded; a box that is dropped has no such input (`ReluLayer.sidesEmpty_sound`). So
the verdict stays sound with the drop: `SetBasedNet.verify_verified` at this bounding.

## Inputs
* `n` – the inputs
* `k` – the outputs
* `K` – the rows of a polytope
* `P` – the number of polytopes
* `L` – the layers
* `gens` – the input dimensions with a generator
* `slots` – the neurons whose errors get a generator, one entry per ReLU layer
* `B` – the bounding
* `f` – the network's function
* `A` – rows of the polytopes
* `b` – offsets of the rows
* `pc` – the case of each polytope
* `margin` – what a row's lower bound must exceed

## Hypotheses
* `hB` – the bounding is sound on the sides of the chain's neurons

## Conclusion
* so is the bounding that drops the boxes without an input on their sides
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =======================================  MAIN THEOREM  ======================================= --

theorem SetBasedNet.dropEmpty_keepsReached {n k K P : ℕ} (L : List (ReluLayer 𝕋))
    (gens : List (Fin n)) (slots : List (GraphSlots 𝕋)) {B : SetBasedNet.Bounding 𝕋 n}
    {f : Vec ℝ n → Vec ℝ k} {A : Fin P → Mat 𝕋 K k} {b : Fin P → Vec 𝕋 K} {pc : Fin P → ℕ}
    {margin : 𝕋} (hB : B.KeepsReached (ReluLayer.HoldsSide n L) f A b pc margin) : -- --- CONCL ---
    (SetBasedNet.dropEmpty n L gens slots B).KeepsReached (ReluLayer.HoldsSide n L) f A b pc
      margin := by -- --- PROOF ---
  intro sets hS
  have h := hB sets hS
  unfold SetBasedNet.dropEmpty
  -- box by box
  generalize B sets = T at h
  clear hS hB
  induction h with
  | nil => exact .nil
  | @cons S T sets Ts hST _ ih =>
    refine .cons ?_ ih
    dsimp only
    split_ifs with hempty
    · -- a dropped box has no input on its sides
      intro z hz hσ
      rw [Bool.and_eq_true] at hempty
      obtain ⟨β, hβ, hX⟩ := Zonotope.containsAt_ofRadii gens S.1 S.2.1 hz
      exact absurd hσ (ReluLayer.sidesEmpty_sound hempty.2 hβ hX)
    · exact hST

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
