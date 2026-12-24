module

public import CORALean.NN.Operations.SetBasedNetCloseEmpty
public import CORALean.NN.Theorems.ReluLayerSidesEmptySound
public import CORALean.NN.Theorems.ZonotopeContainsAtOfRadii

@[expose] public section

/-!
# Closing a box without an input on its sides is sound

Whatever polytopes `e` excludes soundly, `SetBasedNet.closeEmpty` excludes soundly: a box that it
closes has no input on the sides it remembers.

## Inputs
* `n` – the inputs
* `k` – the outputs
* `K` – the rows of a polytope
* `P` – the polytopes
* `L` – the layers
* `gens` – the input dimensions with a generator
* `slots` – the neurons whose errors get a generator, one entry per ReLU layer
* `x` – the center of the box
* `r` – its radii
* `σ` – the sides that the box remembers
* `e` – per polytope whether the box excludes it
* `f` – the network over ℝ
* `A` – rows of the polytopes
* `b` – offsets of the rows
* `pc` – the case of each polytope
* `margin` – what a row must exceed
* `c` – the case of the box

## Hypotheses
* `h` – what `e` excludes is not reached

## Conclusion
* what `closeEmpty` excludes is not reached
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =======================================  MAIN THEOREM  ======================================= --

theorem SetBasedNet.closeEmpty_keepsReached {n k K P : ℕ} (L : List (ReluLayer 𝕋))
    (gens : List (Fin n)) (slots : List (GraphSlots 𝕋)) {x r : Vector 𝕋 n}
    {σ : List SetBasedNet.Side} {e : List Bool} {f : Vec ℝ n → Vec ℝ k} {A : Fin P → Mat 𝕋 K k}
    {b : Fin P → Vec 𝕋 K} {pc : Fin P → ℕ} {margin : 𝕋} {c : ℕ}
    (h : SetBasedNet.KeepsReached (ReluLayer.HoldsSide n L) f A b pc margin x r c σ
      e) : -- --- CONCL ---
    SetBasedNet.KeepsReached (ReluLayer.HoldsSide n L) f A b pc margin x r c σ
      (SetBasedNet.closeEmpty n L gens slots x r σ e) := by -- --- PROOF ---
  unfold SetBasedNet.closeEmpty
  split_ifs with hempty
  · -- a closed box has no input on its sides
    intro z hz hσ
    rw [Bool.and_eq_true] at hempty
    obtain ⟨β, hβ, hX⟩ := Zonotope.containsAt_ofRadii gens x r hz
    exact absurd hσ (ReluLayer.sidesEmpty_sound hempty.2 hβ hX)
  · exact h

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
