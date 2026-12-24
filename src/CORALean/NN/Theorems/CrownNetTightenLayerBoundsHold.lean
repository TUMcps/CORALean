module

public import CORALean.NN.Definitions.CrownNetLayerInputs
public import CORALean.NN.Operations.CrownNetLayerBounds
public import CORALean.NN.Operations.CrownNetTighten
public import CORALean.NN.Theorems.CrownNetTightenTraces

@[expose] public section

/-!
# CROWN's bounds hold of the layers' inputs

The lists that CORA.cpp's `priv_crown_bounds` returns: at every point of the box, the input of each
ReLU layer lies between the lower and the upper bounds of `CrownNet.tighten`, entry by entry, where
it lies in the bounds recorded before.

## Inputs
* `F` – the recorded chain, its activations ReLUs
* `x₀` – the box's center
* `r` – the box's radius
* `o` – Adam's numbers
* `steps` – the steps of the ascent
* `step` – Adam's step
* `windows` – whether each neuron is bounded on its window
* `x` – a point of the box
* `y` – its output

## Hypotheses
* `hx` – the point lies in the box
* `h` – the chain traces `x` to `y`, so its recorded bounds hold

## Conclusion
* the bounds of every ReLU layer hold of its input, entry by entry
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n k : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A chain that traces a point holds the layers' inputs there in its bounds. -/
private theorem CrownNet.aux_hold {n k : ℕ} (F : CrownNet 𝕋 n k) {x : Vec ℝ n} {y : Vec ℝ k}
    (h : F.Traces x y) : -- --- CONCL ---
    List.Forall₂ (fun B z => B.1.size = z.size ∧ B.2.size = z.size ∧
      ∀ (i : ℕ) (l u : 𝕋) (t : ℝ), B.1[i]? = some l → B.2[i]? = some u → z[i]? = some t →
        toReal l ≤ t ∧ t ≤ toReal u) F.layerBounds (F.layerInputs x) := by -- --- PROOF ---
  induction F with
  | nil => exact .nil
  | linear W b rest ih => exact ih h
  | split m rest ih => exact ih h
  | act p l u sl bl su bu rest ih =>
    refine .cons ⟨by simp, by simp, fun i a b t ha hb ht => ?_⟩ (ih h.2)
    -- entry `i` of the three arrays
    obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp ha
    obtain ⟨_, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
    obtain ⟨_, rfl⟩ := Array.getElem?_eq_some_iff.mp ht
    simpa using h.1 ⟨i, by simpa using hi⟩

/-- Cutting the bounds leaves the network as it is. -/
private theorem CrownNet.aux_inputs {x₀ r : Vec 𝕋 n} {o : SetBasedNet.AdamOptions 𝕋} {steps : ℕ}
    {step : 𝕋} (windows : Bool) {m k : ℕ} (F : CrownNet 𝕋 m k) (earlier : Bool)
    (pre : CrownNet 𝕋 n m) (z : Vec ℝ m) : -- --- CONCL ---
    (CrownNet.step_layers x₀ r o steps step windows earlier pre F).layerInputs z =
      F.layerInputs z := by -- --- PROOF ---
  induction F generalizing earlier with
  | nil => rfl
  | linear W b rest ih => exact ih earlier _ _
  | split m rest ih => exact ih earlier _ _
  | act p l u sl bl su bu rest ih => exact congrArg _ (ih true _ _)


-- =======================================  MAIN THEOREM  ======================================= --

theorem CrownNet.tighten_layerBounds_hold (F : CrownNet 𝕋 n k) (x₀ r : Vec 𝕋 n)
    (o : SetBasedNet.AdamOptions 𝕋) (steps : ℕ) (step : 𝕋) (windows : Bool) {x : Vec ℝ n}
    {y : Vec ℝ k} (hx : ∀ j, |x j - toReal (x₀ j)| ≤ toReal (r j))
    (h : F.Traces x y) : -- --- CONCL ---
    List.Forall₂ (fun B z => B.1.size = z.size ∧ B.2.size = z.size ∧
      ∀ (i : ℕ) (l u : 𝕋) (t : ℝ), B.1[i]? = some l → B.2[i]? = some u → z[i]? = some t →
        toReal l ≤ t ∧ t ≤ toReal u)
      (F.tighten x₀ r o steps step windows).layerBounds (F.layerInputs x) := by -- --- PROOF ---
  have ht := CrownNet.aux_hold _ (F.tighten_traces x₀ r o steps step windows hx h)
  rwa [CrownNet.tighten, CrownNet.aux_inputs] at ht

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
