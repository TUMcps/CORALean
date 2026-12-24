module

public import CORALean.NN.Operations.CrownChainBackwardRow
public import CORALean.NN.Theorems.CrownRowThroughProductLeast
public import CORALean.NN.Theorems.CrownRowThroughSoftmaxLeast

@[expose] public section

/-!
# The backward pass through a chain is a lower bound

One induction over the layers, each by its own theorem.

## Inputs
* `F` – the chain
* `α` – the slopes, any
* `ρ` – the row on the outputs
* `x` – the inputs
* `y` – the outputs

## Hypotheses
* `hρ` – the row's gap is not negative
* `h` – the chain maps `x` to `y`, every layer within its bounds

## Conclusion
* the gap is not negative, and the row on the inputs lies below the one on the outputs
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n k : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem CrownChain.backwardRow_least (F : CrownChain 𝕋 n k) (α : List (Array 𝕋))
    (ρ : CrownRow 𝕋 k) (hρ : ∀ j, 0 ≤ toReal (ρ.gap j)) {x : Vec ℝ n} {y : Vec ℝ k}
    (h : F.Traces x y) : -- --- CONCL ---
    (∀ j, 0 ≤ toReal ((F.backwardRow α ρ).gap j)) ∧
      (F.backwardRow α ρ).least x ≤ ρ.least y := by -- --- PROOF ---
  induction F generalizing α with
  | nil => exact ⟨hρ, by rw [show y = x from h]; exact le_rfl⟩
  | linear W b rest ih =>
    obtain ⟨g, b'⟩ := ih α ρ hρ h
    obtain ⟨g', b''⟩ := CrownNet.linear_least W b _ g x
    exact ⟨g', b''.trans b'⟩
  | act p R l u rest ih =>
    obtain ⟨hx, σ, hR, ht⟩ := h
    obtain ⟨g, b'⟩ := ih α.tail ρ hρ ht
    obtain ⟨g', b''⟩ := CrownNet.actLayer_least p R l u (α.headD #[]) hR _ g hx
    exact ⟨g', b''.trans b'⟩
  | product l u m bl bu w rest ih =>
    -- the products on their planes or their line
    obtain ⟨hw, hx, hl, h0, ht⟩ := h
    obtain ⟨g, b'⟩ := ih (α.drop 2) ρ hρ ht
    obtain ⟨g', b''⟩ := CrownRow.throughProduct_least l u m bl bu hw (α.headD #[])
      (α.tail.headD #[]) _ g hx hl h0
    exact ⟨g', b''.trans b'⟩
  | softmax S rest ih =>
    obtain ⟨h1, h2, hx, hz, hR, hR', ht⟩ := h
    obtain ⟨g, b'⟩ := ih (α.drop 2) ρ hρ ht
    obtain ⟨g', b''⟩ := CrownRow.throughSoftmax_least S h1 h2 _ g hx hz hR hR'
    exact ⟨g', b''.trans b'⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
