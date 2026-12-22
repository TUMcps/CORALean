module

public import CORALean.NN.Operations.ReluLayerEncloseChain
public import CORALean.NN.Operations.ReluLayerChainReal
public import CORALean.NN.Definitions.SetBasedNetEnclosesSharing
public import CORALean.NN.Theorems.ReluLayerEncloseLayerContainsAt
public import CORALean.ContSet.Zonotope.Float.Theorems.Basic

@[expose] public section

/-!
# The layer-by-layer zonotope enclosure of a ReLU chain keeps its input's factors

`ReluLayer.encloseChain` encloses the real network of its layers (`ReluLayer.chainReal`), sharing
the input's weights (`SetBasedNet.EnclosesSharing`), at any slopes and with no hypothesis left:
`ReluLayer.encloseLayer_containsAt` layer by layer. A layer that does not read the width so far ends
both chains alike.

## Inputs
* `n` – the inputs
* `L` – the layers
* `s` – the neurons whose errors get a generator, per ReLU layer
* `α` – the slopes of the crossing neurons, per ReLU layer

## Hypotheses
* none

## Conclusion
* the enclosure encloses the real network, sharing the input's weights
-/

-- Authors:       Claude Opus 5.5, Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A cast of the result along `d = d'` keeps an enclosure. -/
private theorem ReluLayer.aux_cast {n d d' : ℕ} {E : Zonotope (Vec 𝕋 n) → Zonotope (Vec 𝕋 d)}
    {D : Vec ℝ n → Prop} {f : Vec ℝ n → Vec ℝ d} (hE : SetBasedNet.EnclosesSharing D E f)
    (e : d = d')
    (h₁ : Zonotope (Vec 𝕋 d) = Zonotope (Vec 𝕋 d')) (h₂ : Vec ℝ d = Vec ℝ d') : -- --- CONCL ---
    SetBasedNet.EnclosesSharing D (fun Z => cast h₁ (E Z))
      (fun x => cast h₂ (f x)) := by -- --- PROOF ---
  subst e
  exact hE


-- =======================================  MAIN THEOREM  ======================================= --

theorem ReluLayer.encloseChain_enclosesSharing (n : ℕ) (L : List (ReluLayer 𝕋))
    (s : List (GraphSlots 𝕋)) (α : List (Array 𝕋)) : -- --- CONCL ---
    SetBasedNet.EnclosesSharing (fun _ => True) (ReluLayer.encloseChain n L s α)
      (ReluLayer.chainReal n L) := by -- --- PROOF ---
  induction L generalizing n s α with
  | nil =>
    intro X β z hβ hz _
    exact ⟨le_rfl, β, hβ, fun _ _ => rfl, hz⟩
  | cons L rest ih =>
    by_cases h : L.c = n
    · -- the layer, then the rest from its outputs on
      subst h
      have e₁ : ReluLayer.encloseChain L.c (L :: rest) s α = fun Z =>
          cast (by rw [ReluLayer.outDim, if_pos rfl]) (ReluLayer.encloseChain L.m rest
            (if L.relu then s.tail else s) (if L.relu then α.tail else α)
              (L.encloseLayer (s.headD .all) (α.headD #[]) Z)) := by
        funext Z
        rw [ReluLayer.encloseChain, dif_pos rfl]
      have e₂ : ReluLayer.chainReal L.c (L :: rest) = fun x =>
          cast (by rw [ReluLayer.outDim, if_pos rfl]) (ReluLayer.chainReal L.m rest
            (if L.relu then fun i =>
              Real.reluUnless (L.pass i) (∑ j, toReal (L.W i j) * x j + toReal (L.b i))
              else fun i => ∑ j, toReal (L.W i j) * x j + toReal (L.b i))) := by
        funext x
        rw [ReluLayer.chainReal, dif_pos rfl]
      rw [e₁, e₂]
      -- the layer keeps the weights, then the rest does
      refine ReluLayer.aux_cast ?_ (by rw [ReluLayer.outDim, if_pos rfl]) _ _
      intro X β z hβ hz _
      obtain ⟨hh, β₁, hβ₁, hag, hmem⟩ :=
        L.encloseLayer_containsAt (s.headD .all) (α.headD #[]) X hβ hz
      obtain ⟨hh', β', hβ', hag', hmem'⟩ := ih L.m _ _ _ β₁ _ hβ₁ hmem trivial
      exact ⟨hh.trans hh', β', hβ', fun j hj => by rw [hag' j (lt_of_lt_of_le hj hh), hag j hj],
        hmem'⟩
    · -- a layer that does not fit ends the chain
      have e₁ : ReluLayer.encloseChain n (L :: rest) s α =
          fun Z => cast (by rw [ReluLayer.outDim, if_neg h]) Z := by
        funext Z
        rw [ReluLayer.encloseChain, dif_neg h]
      have e₂ : ReluLayer.chainReal n (L :: rest) =
          fun x => cast (by rw [ReluLayer.outDim, if_neg h]) x := by
        funext x
        rw [ReluLayer.chainReal, dif_neg h]
      rw [e₁, e₂]
      exact ReluLayer.aux_cast (fun X β z hβ hz _ => ⟨le_rfl, β, hβ, fun _ _ => rfl, hz⟩)
        (by rw [ReluLayer.outDim, if_neg h]) _ _

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
