module

public import CORALean.NN.Operations.CrownNetEnclose
public import CORALean.NN.Definitions.CrownNetTraces
public import CORALean.NN.Theorems.CrownNetEncloseActHolds
public import CORALean.NN.Theorems.ReluLayerEncloseLayerContainsAt

@[expose] public section

/-!
# The zonotope of a recorded ReLU chain holds its outputs

Layer by layer, at weights that extend those of the input. The input of a ReLU lies in the bounds
recorded and in the zonotope's interval, so in the cut of both, where the lines hold.

## Inputs
* `F` – the chain
* `s` – the neurons whose errors get a generator
* `Z` – the set of the inputs
* `β` – weights
* `x` – a point of the set
* `y` – its output

## Hypotheses
* `hβ` – the weights lie in `[-1, 1]`
* `hx` – `Z` holds the input at `β`
* `h` – the chain traces `x` to `y`

## Conclusion
* the zonotope holds `y` at some weights
-/

-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic Matrix

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n k : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem CrownNet.enclose_containsAt (F : CrownNet 𝕋 n k) (s : List (GraphSlots 𝕋))
    (Z : Zonotope (Vec 𝕋 n)) {β : ℕ → ℝ} {x : Vec ℝ n} {y : Vec ℝ k} (hβ : ∀ j, |β j| ≤ 1)
    (hx : Z.ContainsAt (fun j => β j.1) x) (h : F.Traces x y) : -- --- CONCL ---
    ∃ β' : ℕ → ℝ, (F.enclose s Z).ContainsAt (fun j => β' j.1) y := by -- --- PROOF ---
  induction F generalizing s β with
  | nil => exact ⟨β, h ▸ hx⟩
  | linear W b rest ih =>
    obtain ⟨-, β₁, hβ₁, -, hmem⟩ :=
      (⟨_, _, W, b, false, fun _ => false⟩ : ReluLayer 𝕋).encloseLayer_containsAt .all #[] Z hβ hx
    exact ih s _ hβ₁ hmem h
  | split m rest ih => exact ih s Z hβ hx h
  | act p l u sl bl su bu rest ih =>
    obtain ⟨-, -, β', hβ', -, hmem⟩ :=
      CrownNet.encloseAct_holds p l u (s.headD .all) Z hβ hx h.1
    exact ih s.tail _ hβ' hmem h.2

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
