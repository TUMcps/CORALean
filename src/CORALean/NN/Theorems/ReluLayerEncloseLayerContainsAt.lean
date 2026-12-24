module

public import CORALean.NN.Theorems.GraphActImagesTotal
public import CORALean.NN.Theorems.GraphNetRunTotal
public import CORALean.NN.Operations.ReluLayerEncloseLayer
public import CORALean.NN.Theorems.EvaluateGraphContainsAt
public import CORALean.NN.Layers.Theorems.ReluRelaxationUnlessEncloses
public import CORALean.NN.Layers.Definitions.ReluUnless
public import CORALean.ContSet.Zonotope.Float.Theorems.Basic

@[expose] public section

/-!
# The enclosure of a layer keeps its input's factors, at any slopes

The layer is a one-layer graph network whose exact image is `W x + b`, then `relu` where the layer
has one: `reluRelaxationUnless_encloses` holds at any slope, `GraphNet.evaluateGraph_containsAt`
carries the weights through it.

## Inputs
* `L` – the layer
* `s` – the neurons whose errors get a generator
* `α` – the slopes of its crossing neurons
* `X` – the input set
* `β` – weights of a point of it
* `z` – the point

## Hypotheses
* `hβ` – the weights lie in `[-1, 1]`
* `hz` – `z` is `X`'s point at `β`

## Conclusion
* the layer's real output at `z` is in the enclosure at weights extending `β`
-/

-- Authors:       Claude Opus 5.6, Claude Sonnet 5.6
-- Written:       21-December-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =======================================  MAIN THEOREM  ======================================= --

theorem ReluLayer.encloseLayer_containsAt (L : ReluLayer 𝕋) (s : GraphSlots 𝕋)
    (α : Array 𝕋)
    (X : Zonotope (Vec 𝕋 L.c)) {β : ℕ → ℝ} {z : Vec ℝ L.c} (hβ : ∀ j, |β j| ≤ 1)
    (hz : X.ContainsAt (fun j => β j.1) z) : -- --- CONCL ---
    let v : Vec ℝ L.m := fun i => ∑ j, toReal (L.W i j) * z j + toReal (L.b i)
    X.h ≤ (L.encloseLayer s α X).h ∧
      ∃ β' : ℕ → ℝ, (∀ j, |β' j| ≤ 1) ∧ (∀ j < X.h, β' j = β j) ∧
        (L.encloseLayer s α X).ContainsAt (fun j => β' j.1)
          (if L.relu then fun i => Real.reluUnless (L.pass i) (v i) else v) := by -- --- PROOF ---
  intro v
  rw [ReluLayer.encloseLayer, Zonotope.materialise_eq]
  -- the exact activation the float one encloses
  obtain ⟨a, ha, hav⟩ : ∃ a : Real.GraphAct L.m, (ReluLayer.step_graphLayer L s α).act.Images a ∧
      a.apply v = if L.relu then fun i => Real.reluUnless (L.pass i) (v i) else v := by
    cases hr : L.relu
    · refine ⟨.identity, ?_, rfl⟩
      simp only [ReluLayer.step_graphLayer, hr, Bool.false_eq_true, if_false]
      exact .identity
    · refine ⟨.elementwise fun i => Real.reluUnless (L.pass i), ?_, rfl⟩
      simp only [ReluLayer.step_graphLayer, hr, if_true]
      exact GraphAct.images_total (s.carry L.pass) fun _ => reluRelaxationUnless_encloses _ _
  have hR : (GraphNet.layer (ReluLayer.step_graphLayer L s α) .done).Images
      (.layer ((ReluLayer.step_graphLayer L s α).toReal a) .done) := .layer ha .done
  obtain ⟨hh, β', hβ', hag, hmem⟩ := GraphNet.evaluateGraph_containsAt hR X hβ hz
    (GraphNet.run_total _ X ⟨by
      cases h : L.relu <;> simp [ReluLayer.step_graphLayer, h, GraphAct.IsTotal], trivial⟩)
  refine ⟨hh, β', hβ', hag, ?_⟩
  -- the exact network at `z` is the layer's map
  have hv : v = ((ReluLayer.step_graphLayer L s α).toReal a).preact
      (GraphEnv.cons z fun i => i.elim0) := by
    funext i
    simp only [Real.GraphLayer.preact, GraphLayer.toReal, ReluLayer.step_graphLayer, v,
      List.map_nil, List.sum_nil, add_zero]
    rfl
  rw [← hav, hv]
  exact hmem

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
