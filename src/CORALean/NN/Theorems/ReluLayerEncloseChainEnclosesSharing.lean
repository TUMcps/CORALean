module

public import CORALean.NN.Operations.ReluLayerEncloseChain
public import CORALean.NN.Operations.ReluLayerChainReal
public import CORALean.NN.Definitions.SetBasedNetEnclosesSharing
public import CORALean.NN.Theorems.EvaluateGraphContainsAt
public import CORALean.NN.Layers.Theorems.ReluRelaxationEncloses
public import CORALean.ContSet.Zonotope.Float.Theorems.Basic

@[expose] public section

/-!
# The layer-by-layer zonotope enclosure of a ReLU chain keeps its input's factors

`ReluLayer.encloseChain` encloses the real network of its layers (`ReluLayer.chainReal`), sharing
the input's weights (`SetBasedNet.EnclosesSharing`), with no hypothesis left: each layer is a
one-layer graph network whose exact image is `W x + b`, then `relu` where the layer has one, since
`reluRelaxation_encloses` says CORALean's ReLU line encloses `relu`; and
`GraphNet.evaluateGraph_containsAt` carries the weights through it. A layer that does not read the
width so far ends both chains alike.

## Inputs
* `n` – the inputs
* `L` – the layers

## Hypotheses
* none

## Conclusion
* the enclosure encloses the real network, sharing the input's weights
-/

-- Authors:       Claude Opus 5.5
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A cast of the result along `d = d'` keeps an enclosure. -/
private theorem ReluLayer.aux_cast {n d d' : ℕ} {E : Zonotope (Vec 𝕋 n) → Zonotope (Vec 𝕋 d)}
    {f : Vec ℝ n → Vec ℝ d} (hE : SetBasedNet.EnclosesSharing E f) (e : d = d')
    (h₁ : Zonotope (Vec 𝕋 d) = Zonotope (Vec 𝕋 d')) (h₂ : Vec ℝ d = Vec ℝ d') :
    SetBasedNet.EnclosesSharing (fun Z => cast h₁ (E Z)) (fun x => cast h₂ (f x)) := by
  subst e
  exact hE

/-- One layer, as a graph network, keeps the weights of its input and maps it to `W x + b`, then
`relu` where the layer has one. -/
private theorem ReluLayer.aux_layer (L : ReluLayer 𝕋) (X : Zonotope (Vec 𝕋 L.c)) {β : ℕ → ℝ}
    {z : Vec ℝ L.c} (hβ : ∀ j, |β j| ≤ 1) (hz : X.ContainsAt (fun j => β j.1) z) : -- --- CONCL ---
    let v : Vec ℝ L.m := fun i => ∑ j, toReal (L.W i j) * z j + toReal (L.b i)
    X.h ≤ ((GraphNet.layer (ReluLayer.step_graphLayer L) .done).evaluateGraph X).h ∧
      ∃ β' : ℕ → ℝ, (∀ j, |β' j| ≤ 1) ∧ (∀ j < X.h, β' j = β j) ∧
        ((GraphNet.layer (ReluLayer.step_graphLayer L) .done).evaluateGraph X).ContainsAt
          (fun j => β' j.1) (if L.relu then fun i => Real.relu (v i) else v) := by -- --- PROOF ---
  intro v
  -- the exact activation the float one encloses
  obtain ⟨a, ha, hav⟩ : ∃ a : Real.GraphAct L.m, (ReluLayer.step_graphLayer L).act.Images a ∧
      a.apply v = if L.relu then fun i => Real.relu (v i) else v := by
    cases hr : L.relu
    · refine ⟨.identity, ?_, rfl⟩
      simp only [ReluLayer.step_graphLayer, hr, Bool.false_eq_true, if_false]
      exact .identity
    · refine ⟨.elementwise Real.relu, ?_, rfl⟩
      simp only [ReluLayer.step_graphLayer, hr, if_true]
      exact .elementwise true (reluRelaxation_encloses reluSlope)
  have hR : (GraphNet.layer (ReluLayer.step_graphLayer L) .done).Images
      (.layer ((ReluLayer.step_graphLayer L).toReal a) .done) := .layer ha .done
  obtain ⟨hh, β', hβ', hag, hmem⟩ := GraphNet.evaluateGraph_containsAt hR X hβ hz
  refine ⟨hh, β', hβ', hag, ?_⟩
  -- the exact network at `z` is the layer's map
  have hv : v = ((ReluLayer.step_graphLayer L).toReal a).preact
      (GraphEnv.cons z fun i => i.elim0) := by
    funext i
    simp only [Real.GraphLayer.preact, GraphLayer.toReal, ReluLayer.step_graphLayer, v,
      List.map_nil, List.sum_nil, add_zero]
    rfl
  rw [← hav, hv]
  exact hmem


-- =======================================  MAIN THEOREM  ======================================= --

theorem ReluLayer.encloseChain_enclosesSharing (n : ℕ) (L : List (ReluLayer 𝕋)) : -- --- CONCL ---
    SetBasedNet.EnclosesSharing (ReluLayer.encloseChain n L)
      (ReluLayer.chainReal n L) := by -- --- PROOF ---
  induction L generalizing n with
  | nil =>
    intro X β z hβ hz
    exact ⟨le_rfl, β, hβ, fun _ _ => rfl, hz⟩
  | cons L rest ih =>
    by_cases h : L.c = n
    · -- the layer, then the rest from its outputs on
      subst h
      have e₁ : ReluLayer.encloseChain L.c (L :: rest) = fun Z =>
          cast (by rw [ReluLayer.outDim, if_pos rfl]) (ReluLayer.encloseChain L.m rest
            ((GraphNet.layer (ReluLayer.step_graphLayer L) .done).evaluateGraph Z).materialise) :=
        by
        funext Z
        rw [ReluLayer.encloseChain, dif_pos rfl]
      have e₂ : ReluLayer.chainReal L.c (L :: rest) = fun x =>
          cast (by rw [ReluLayer.outDim, if_pos rfl]) (ReluLayer.chainReal L.m rest
            (if L.relu then fun i => Real.relu (∑ j, toReal (L.W i j) * x j + toReal (L.b i))
              else fun i => ∑ j, toReal (L.W i j) * x j + toReal (L.b i))) := by
        funext x
        rw [ReluLayer.chainReal, dif_pos rfl]
      rw [e₁, e₂]
      -- the layer keeps the weights, then the rest does
      refine ReluLayer.aux_cast ?_ (by rw [ReluLayer.outDim, if_pos rfl]) _ _
      intro X β z hβ hz
      obtain ⟨hh, β₁, hβ₁, hag, hmem⟩ := ReluLayer.aux_layer L X hβ hz
      obtain ⟨hh', β', hβ', hag', hmem'⟩ := ih L.m
        ((GraphNet.layer (ReluLayer.step_graphLayer L) .done).evaluateGraph X).materialise β₁ _ hβ₁
        (by rw [Zonotope.materialise_eq]; exact hmem)
      exact ⟨hh.trans hh', β', hβ', fun j hj => by rw [hag' j (lt_of_lt_of_le hj hh), hag j hj],
        hmem'⟩
    · -- a layer that does not fit ends the chain
      have e₁ : ReluLayer.encloseChain n (L :: rest) =
          fun Z => cast (by rw [ReluLayer.outDim, if_neg h]) Z := by
        funext Z
        rw [ReluLayer.encloseChain, dif_neg h]
      have e₂ : ReluLayer.chainReal n (L :: rest) =
          fun x => cast (by rw [ReluLayer.outDim, if_neg h]) x := by
        funext x
        rw [ReluLayer.chainReal, dif_neg h]
      rw [e₁, e₂]
      exact ReluLayer.aux_cast (fun X β z hβ hz => ⟨le_rfl, β, hβ, fun _ _ => rfl, hz⟩)
        (by rw [ReluLayer.outDim, if_neg h]) _ _

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
