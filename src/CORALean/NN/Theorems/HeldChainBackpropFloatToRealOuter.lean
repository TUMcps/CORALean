module

public import CORALean.NN.Theorems.HeldChainBackpropFloatOuter
public import CORALean.NN.Operations.Basic

@[expose] public section

/-!
# The float held backpropagation encloses the real one of the chain it denotes

Every float held chain `c` stands for the real chain it denotes, `c.toReal`: the layers agree by
construction, so `HeldChain.Encloses` holds with nothing to assume, and `HeldChain.backprop_outer`
then gives, for an output gradient `g` in the box `G`, the real `c.toReal.backprop g` in the box the
float `c.backprop G` returns. This is the theorem of the chain any caller builds, the slopes the
forward pass computed held as they are (CORA's backpropagation without `exact_backprop`).

## Inputs
* `n` – input width
* `k` – output width
* `c` – float held chain
* `G` – float box of the output gradient
* `g` – real output gradient

## Hypotheses
* `hg` – the gradient lies in its box

## Conclusion
* the real backpropagation of the chain's reading lies in the float box
-/

-- Authors:       Claude Opus 5.5
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A float held chain stands for its real reading. -/
private theorem HeldChain.aux_encloses_toReal {n k : ℕ} (c : HeldChain 𝕋 n k) :
    c.Encloses c.toReal := by
  induction c with
  | nil => exact .nil
  | linear W rest ih => exact .linear ih
  | slope s rest ih => exact .slope ih


-- =======================================  MAIN THEOREM  ======================================= --

theorem HeldChain.backprop_toReal_outer {n k : ℕ} (c : HeldChain 𝕋 n k) (G : Interval (Vec 𝕋 k))
    {g : Vec ℝ k} (hg : g ∈ G.toSet) :
    c.toReal.backprop g ∈ (c.backprop G).toSet :=
  HeldChain.backprop_outer (HeldChain.aux_encloses_toReal c) G hg

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
