module

public import CORALean.ContSet.PolyZonotope.Float.Theorems.TracksMtimesPlus
public import CORALean.NN.Layers.Definitions.Relaxation
public import CORALean.NN.Layers.Definitions.TracksPoly
public import CORALean.NN.Layers.Operations.ActivationGI
public import CORALean.NN.Layers.Theorems.ActivationDeviationMem
public import CORALean.NN.Layers.Theorems.ActivationEncloseEq

@[expose] public section

/-!
# An activation layer keeps the generators of a polynomial zonotope in front

`Layer.activation_tracks` on polynomial zonotopes, the box of the relaxation in the independent
generators (`Layer.activationGI`): the image has the generators of the set first, each scaled by its
coordinate's slope, and the box's after them. Soundness of the relaxation is all it asks.

## Inputs
* `R` – relaxation of the activation
* `σ` – activation

## Hypotheses
* `hR` – relaxation is sound for the activation

## Conclusion
* the layer tracks the activation applied coordinatewise
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float
open scoped CORALean.Float

variable {𝕋 : Type} [Float.FloatOps 𝕋] [Float.SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Layer.activationGI_tracksPoly {R : Relaxation 𝕋} {σ : ℝ → ℝ}
    (hR : R.Encloses σ) : -- --- CONCL ---
    (Layer.activationGI (n := n) R).TracksPoly fun x i => σ (x i) := by -- --- PROOF ---
  intro X
  -- the deviation from the slopes is in the box of the set's box
  have h := PolyZonotope.tracks_mtimes_plus (R.step_slopeMat X.interval) (R.box X.interval) X
    (f := fun x i => σ (x i)) (fun x hx => Relaxation.deviation_mem_box (P := fun _ _ => True)
      ⟨fun _ hl hu => hR.sound hl hu⟩ (PolyZonotope.interval_contains X hx) fun _ => trivial)
  -- the layer is this sum, stored
  have e : (Layer.activationGI (n := n) R).enclose X = (PolyZonotope.mtimes
      (R.step_slopeMat X.interval) X).plus (R.box X.interval).zonotope.ofIndep := by
    letI : Float.OfInterval 𝒫𝒵[𝕋] 𝕋 := Float.OfInterval.polyIndep
    change (Layer.activation (S := 𝒫𝒵[𝕋]) R).enclose X = _
    rw [Layer.activation_enclose_eq]
    change ((PolyZonotope.mtimes _ X).materialise.plus _).materialise = _
    rw [PolyZonotope.materialise_eq, PolyZonotope.materialise_eq]
    rfl
  rw [e]
  exact h

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
