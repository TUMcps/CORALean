module

public import CORALean.NN.Definitions.CrownNetTraces
public import CORALean.NN.Operations.CrownNetAppend

@[expose] public section

/-!
# A chain and then another trace through the value between them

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
* the joined chain maps `x` to `y`, every ReLU's input within its bounds
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m k : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem CrownNet.append_traces (F : CrownNet 𝕋 n m) (G : CrownNet 𝕋 m k)
    {x : Vec ℝ n} {z : Vec ℝ m} {y : Vec ℝ k} (hF : F.Traces x z)
      (hG : G.Traces z y) : -- --- CONCL ---
    (F.append G).Traces x y := by -- --- PROOF ---
  induction F with
  | nil => exact hF ▸ hG
  | linear W b rest ih => exact ih G hF hG
  | split m rest ih => exact ih G hF hG
  | act p l u sl bl su bu rest ih => exact ⟨hF.1, ih G hF.2 hG⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
