module

public import CORALean.NN.Operations.ReluLayerEnclosures
public import CORALean.NN.Theorems.ReluLayerHeldChainEnclosesSharing
public import CORALean.NN.Theorems.ReluLayerReluRowsEncloseChain

@[expose] public section

/-!
# A ReLU chain's enclosures enclose it, whatever gets a generator

## Inputs
* `n` – the inputs
* `L` – the layers
* `gens` – the input dimensions with a generator in the check
* `slots` – the neurons whose errors get a generator there
* `openGens` – the input dimensions with a generator in an open box
* `openSlots` – the neurons there
* `openNeurons` – the neurons with ReLU rows there
* `splits` – the splits of an open box

## Hypotheses
* none

## Conclusion
* every zonotope of the run encloses the real network at the inputs on the sides it remembers,
  sharing the input's weights, the rows hold at these, and one side of a neuron holds at any input
-/

-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- Rows that hold with an enclosure of a function hold with one of another, up to a cast of the
outputs, where the two agree. -/
private theorem ReluLayer.aux_castRowsAt {n d d' : ℕ} {D D' : Vec ℝ n → Prop}
    {E : Zonotope (Vec 𝕋 n) → Zonotope (Vec 𝕋 d)} {rows : Zonotope (Vec 𝕋 n) → List (Array 𝕋 × 𝕋)}
    {f : Vec ℝ n → Vec ℝ d} {g : Vec ℝ n → Vec ℝ d'}
    (hE : SetBasedNet.EnclosesSharingRows D E rows f) (e : d = d')
    (h₁ : Zonotope (Vec 𝕋 d) = Zonotope (Vec 𝕋 d')) (h₂ : Vec ℝ d = Vec ℝ d')
    (hD : ∀ z, D' z → D z) (hfg : ∀ z, D' z → cast h₂ (f z) = g z) : -- --- CONCL ---
    SetBasedNet.EnclosesSharingRows D' (fun Z => cast h₁ (E Z)) rows g := by -- --- PROOF ---
  subst e
  intro X β z hβ hz hz'
  rw [← hfg z hz']
  exact hE X β z hβ hz (hD z hz')

/-- One side of a neuron holds at any input. -/
private theorem ReluLayer.aux_sides (n : ℕ) (L : List (ReluLayer 𝕋)) (l i : ℕ)
    (z : Vec ℝ n) : -- --- CONCL ---
    ReluLayer.HoldsSide n L (l, i, false) z ∨
      ReluLayer.HoldsSide n L (l, i, true) z := by -- --- PROOF ---
  induction L generalizing n l with
  | nil => exact Or.inl trivial
  | cons L rest ih =>
    by_cases h : L.c = n
    swap
    · left
      rw [ReluLayer.HoldsSide, dif_neg h]
      trivial
    subst h
    rw [ReluLayer.HoldsSide, ReluLayer.HoldsSide, dif_pos rfl, dif_pos rfl]
    simp only [Bool.false_eq_true, if_false, if_true]
    split_ifs with _ hl
    · -- the layer's own neuron
      by_cases hi : i < L.m
      · rcases le_total (∑ j, toReal (L.W ⟨i, hi⟩ j) * z j + toReal (L.b ⟨i, hi⟩)) 0 with h | h
        · exact Or.inl fun _ _ => by simpa using h
        · exact Or.inr fun _ _ => by simpa using h
      · exact Or.inl fun hi' => absurd hi' hi
    · exact ih _ _ _
    · exact ih _ _ _


-- =======================================  MAIN THEOREM  ======================================= --

theorem ReluLayer.enclosures_encloses (n : ℕ) (L : List (ReluLayer 𝕋)) (gens : List (Fin n))
    (slots : List (GraphSlots 𝕋)) (openGens : Vector 𝕋 n → Vector 𝕋 n → List (Fin n))
    (openSlots : Vector 𝕋 n → List (GraphSlots 𝕋))
    (openNeurons : ℕ → ℕ → Vector 𝕋 n → Zonotope (Vec 𝕋 n) → List (ℕ × ℕ))
    (splits : SetBasedNet.SplitChoice 𝕋 n (ReluLayer.outDim n L)) : -- --- CONCL ---
    (ReluLayer.enclosures n L gens slots openGens openSlots openNeurons splits).Encloses
      (ReluLayer.HoldsSide n L) (ReluLayer.chainReal n L) := by -- --- PROOF ---
  refine ⟨fun σ => ReluLayer.heldChain_enclosesSharing n L σ slots [],
    fun l i z => ReluLayer.aux_sides n L l i z, fun i j x σ τ => ?_⟩
  -- the rows of the held chain, at an input on the sides
  intro X β z hβ hz hD
  have hσ : ∀ a ∈ σ, ReluLayer.HoldsSide n L a z := fun a ha => hD a (List.mem_append_left _ ha)
  have hheld := ReluLayer.hold_chainReal n L σ hσ
  exact ReluLayer.aux_castRowsAt (D' := fun z' => z' = z)
    (rows := fun X' => ReluLayer.reluRows n (ReluLayer.hold L σ) (openSlots x)
      (openNeurons i j x X) X' ++ τ.map (ReluLayer.sideRow n (ReluLayer.hold L σ) (openSlots x) X'))
    (ReluLayer.reluRows_encloseChain n (ReluLayer.hold L σ) (openSlots x) (openNeurons i j x X) τ)
    (ReluLayer.hold_outDim n L σ) _ _
    (fun _ h a ha => h ▸ hheld.2 a (hD a (List.mem_append_right _ ha))) (fun _ h => h ▸ hheld.1)
    X β z hβ hz rfl

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
