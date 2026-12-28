module

public import CORALean.NN.Definitions.Basic
public import CORALean.NN.Operations.SnakeOrder

@[expose] public section

/-!
# `inputOrderBy`

The ranking of `getInputNeuronOrder` read off a given sensitivity matrix `S`, so that any choice
of derivative at a kink can fill `S`.

## Inputs
* `n` – input width
* `m` – output width
* `S` – sensitivity of the outputs in the inputs
* `method` – ranking method
* `inputSize` – image size, if given

## Output
* input neuron indices in ranked order
-/

-- Authors:       Claude Opus 5.5, Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Classical


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The ranking read off a sensitivity matrix `S`: the rest of `getInputNeuronOrder` once the
sensitivity is computed, so that any choice of derivative at a kink can fill `S`. -/
noncomputable def inputOrderBy {n m : ℕ} (S : Mat ℝ m n) (method : InputOrderMethod)
    (inputSize : Option (ℕ × ℕ × ℕ)) : List ℕ :=
  match method with
  | .inOrder => List.range (match inputSize with | none => n | some (h, w, _) => h * w)
  | .snake =>
    match inputSize with
    | none => []
    | some (h, w, _) => snakeOrder h w fun i j => (i : ℕ) + h * j
  | .sensitivity =>
    -- the mean over the output neurons of the absolute entries
    let S₁ : ℕ → ℝ := fun j => if hj : j < n then (∑ i, |S i ⟨j, hj⟩|) / m else 0
    match inputSize with
    | none => (List.range n).mergeSort fun a b => decide (S₁ a ≤ S₁ b)
    | some (h, w, ch) =>
      -- the mean across channels
      let S₂ : ℕ → ℝ := fun p => (∑ k ∈ Finset.range ch, S₁ (p + h * w * k)) / ch
      (List.range (h * w)).mergeSort fun a b => decide (S₂ a ≤ S₂ b)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
