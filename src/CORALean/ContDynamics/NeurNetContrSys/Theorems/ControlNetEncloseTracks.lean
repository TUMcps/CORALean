module

public import CORALean.ContDynamics.NeurNetContrSys.Operations.ControlNetEnclose
public import CORALean.ContSet.Zonotope.Float.Instances
public import CORALean.NN.Layers.Theorems.Basic
public import CORALean.NN.Layers.Theorems.CompTracks
public import CORALean.NN.Layers.Theorems.LinearTracks
public import CORALean.NN.Layers.Theorems.ReluTracks
public import CORALean.NN.Layers.Theorems.SigmoidRegressionExactTracks
public import CORALean.NN.Layers.Theorems.TanhRegressionExactTracks
public import CORALean.NN.Layers.Theorems.TanhRegressionTracks
public import CORALean.NN.Layers.Theorems.TanhSinghTracks

@[expose] public section

/-!
# The enclosure of a controller keeps the generators of the state set

By induction on the layers: each keeps the generators of its argument in front of its image and
holds its function at the same weights (`Layer.Tracks`), and tracking composes
(`Layer.comp_tracks`).

## Inputs
* `N` – controller

## Hypotheses
* none

## Conclusion
* the enclosure of every zonotope tracks the controller's function
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float SoundFloatArithmetic
open scoped CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- One layer tracks its function. -/
private theorem aux_layer_tracks (L : ControlLayer 𝕋 n m) : -- --- CONCL ---
    (L.propagate (S := 𝒵[𝕋])).Tracks L.eval := by -- --- PROOF ---
  cases L with
  | linear W b => exact Layer.linear_tracks W b
  | relu => exact Layer.relu_tracks _
  | leakyRelu α hα => exact Layer.leakyRelu_tracks α ((toReal_le_of_le hα).trans_eq toReal_one) _
  | sigmoid rule k =>
    cases rule
    · exact Layer.sigmoidSingh_tracks k
    · exact Layer.sigmoid_tracks k
    · exact Layer.sigmoidRegression_tracks k
    · exact Layer.sigmoidRegressionExact_tracks k
  | tanh rule k =>
    cases rule
    · exact Layer.tanhSingh_tracks k
    · exact Layer.tanh_tracks k
    · exact Layer.tanhRegression_tracks k
    · exact Layer.tanhRegressionExact_tracks k


-- =======================================  MAIN THEOREM  ======================================= --

theorem ControlNet.enclose_tracks (N : ControlNet 𝕋 n m) :
    (⟨N.enclose (S := 𝒵[𝕋])⟩ : Layer 𝒵[𝕋] n m).Tracks N.eval := by
  induction N with
  | nil => exact fun X => ⟨le_rfl, fun β x hx => ⟨β, fun _ => rfl, hx⟩⟩
  | cons L rest ih => exact Layer.comp_tracks ih (aux_layer_tracks L)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
