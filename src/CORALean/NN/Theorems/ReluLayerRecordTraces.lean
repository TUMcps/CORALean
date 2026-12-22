module

public import CORALean.NN.Operations.ReluLayerRecord
public import CORALean.NN.Operations.ReluLayerChainReal
public import CORALean.NN.Definitions.CrownNetTraces
public import CORALean.NN.Theorems.ReluLayerEncloseLayerContainsAt
public import CORALean.ContSet.Conversion.Float.Theorems.ZonotopeIntervalContains

@[expose] public section

/-!
# The record of a ReLU chain traces its real network

At a point of the input set, every ReLU's input lies in its recorded bounds: before each ReLU the
point `W x + b` is in the layer's zonotope (`ReluLayer.encloseLayer_containsAt`), so in its box,
and the layer's output is in the next layer's input set.

## Inputs
* `n` – the inputs
* `L` – the layers
* `s` – the neurons whose errors get a generator, per ReLU layer
* `Z` – the input set
* `β` – weights of a point of it
* `z` – the point

## Hypotheses
* `hβ` – the weights lie in `[-1, 1]`
* `hz` – `z` is `Z`'s point at `β`

## Conclusion
* the record traces `z` to the real network's output
-/

-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A cast of the output's dimension keeps a trace. -/
private theorem ReluLayer.aux_cast {n d d' : ℕ} {F : CrownNet 𝕋 n d} {x : Vec ℝ n} {y : Vec ℝ d}
    (e : d = d') (h₁ : CrownNet 𝕋 n d = CrownNet 𝕋 n d') (h₂ : Vec ℝ d = Vec ℝ d')
    (h : F.Traces x y) : (cast h₁ F).Traces x (cast h₂ y) := by
  subst e
  exact h


-- =======================================  MAIN THEOREM  ======================================= --

theorem ReluLayer.record_traces (n : ℕ) (L : List (ReluLayer 𝕋)) (s : List (GraphSlots 𝕋))
    (Z : Zonotope (Vec 𝕋 n))
    {β : ℕ → ℝ} {z : Vec ℝ n} (hβ : ∀ j, |β j| ≤ 1)
    (hz : Z.ContainsAt (fun j => β j.1) z) : -- --- CONCL ---
    (ReluLayer.record n L s Z).Traces z (ReluLayer.chainReal n L z) := by -- --- PROOF ---
  induction L generalizing n s β with
  | nil => exact rfl
  | cons L rest ih =>
    by_cases h : L.c = n
    · subst h
      rw [ReluLayer.record, dif_pos rfl, ReluLayer.chainReal, dif_pos rfl]
      refine ReluLayer.aux_cast (by rw [ReluLayer.outDim, if_pos rfl]) _ _ ?_
      obtain ⟨-, β₁, hβ₁, -, hmem⟩ := L.encloseLayer_containsAt (s.headD .all) #[] Z hβ hz
      have hnext := ih L.m (if L.relu then s.tail else s) _ hβ₁ hmem
      rw [CrownNet.Traces]
      cases hr : L.relu
      · simpa [hr] using hnext
      · -- the point before the ReLU lies in the recorded box
        obtain ⟨-, β₂, -, -, hpre⟩ :=
          ({ L with relu := false } : ReluLayer 𝕋).encloseLayer_containsAt .all #[] Z hβ hz
        have hbox := Zonotope.interval_contains _ (Zonotope.mem_toSet_iff_containsAt.mpr ⟨_, hpre⟩)
        rw [← Interval.materialise_eq (Zonotope.interval _)] at hbox
        rw [if_pos hr, if_pos hr] at hnext
        rw [if_pos rfl, if_pos rfl, CrownNet.Traces]
        exact ⟨hbox, hnext⟩
    · rw [ReluLayer.record, dif_neg h, ReluLayer.chainReal, dif_neg h]
      exact ReluLayer.aux_cast (by rw [ReluLayer.outDim, if_neg h]) _ _ rfl

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
