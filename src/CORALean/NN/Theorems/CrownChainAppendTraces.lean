module

public import CORALean.NN.Definitions.CrownChainTraces
public import CORALean.NN.Operations.CrownChainAppend

@[expose] public section

/-!
# A chain and then another through the value between them

What `F` maps to `z` and `G` maps on to `y`, both within their bounds, the joined chain maps to `y`.

## Inputs
* `F` – the first chain
* `G` – the second chain
* `x` – the first chain's input
* `z` – the value between them
* `y` – the second chain's output

## Hypotheses
* `hF` – `F` maps `x` to `z`
* `hG` – `G` maps `z` to `y`

## Conclusion
* the joined chain maps `x` to `y`, every layer within its bounds
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m k : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem CrownChain.append_traces (F : CrownChain 𝕋 n m) (G : CrownChain 𝕋 m k)
    {x : Vec ℝ n} {z : Vec ℝ m} {y : Vec ℝ k} (hF : F.Traces x z)
      (hG : G.Traces z y) : -- --- CONCL ---
    (F.append G).Traces x y := by -- --- PROOF ---
  induction F with
  | nil => exact hF ▸ hG
  | linear W b rest ih => exact ih G hF hG
  | act p R l u rest ih =>
    obtain ⟨h1, σ, h2, h3⟩ := hF
    exact ⟨h1, σ, h2, ih G h3 hG⟩
  | product l u m bl bu w rest ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := hF
    exact ⟨h1, h2, h3, h4, ih G h5 hG⟩
  | softmax S rest ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hF
    exact ⟨h1, h2, h3, h4, h5, h6, ih G h7 hG⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
