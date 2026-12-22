module

public import CORALean.ContDynamics.NeurNetContrSys.Operations.ControlNetEnclosePoly
public import CORALean.ContSet.PolyZonotope.Float.Theorems.DropZeroIndepFromTracks
public import CORALean.ContSet.PolyZonotope.Float.Theorems.TracksTrans
public import CORALean.NN.Layers.Theorems.ActivationTracksPoly
public import CORALean.NN.Layers.Theorems.Basic
public import CORALean.ContSet.Interval.Float.Theorems.MemPoint
public import CORALean.ContSet.PolyZonotope.Float.Theorems.TracksMtimesPlus
public import CORALean.NN.Layers.Theorems.OfAffineConjEncloses
public import CORALean.NN.Layers.Theorems.ReluRelaxationEncloses
public import CORALean.NN.Layers.Theorems.SigmoidRegressionExactRelaxationEncloses
public import CORALean.NN.Layers.Theorems.TanhRegressionRelaxationEncloses
public import CORALean.NN.Layers.Theorems.TanhSinghRelaxationEncloses

@[expose] public section

/-!
# The enclosure of a controller keeps the generators of a polynomial zonotope

`ControlNet.enclose_tracks` on polynomial zonotopes: each layer keeps the generators of its argument
in front of its image and holds its function at the same factor values (`Layer.TracksPoly`), the
zero generators it adds can go (`PolyZonotope.Tracks.dropZeroIndepFrom`), and tracking composes.

## Inputs
* `N` – controller
* `X` – set of states

## Hypotheses
* none

## Conclusion
* the enclosure tracks the controller's function over the set
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float SoundFloatArithmetic
open Matrix
open scoped CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The linear layer keeps the generators in front, the bias a zero-width independent box. -/
private theorem aux_linear_tracksPoly (W : Mat 𝕋 m n) (b : Vec 𝕋 m) : -- --- CONCL ---
    letI : OfInterval 𝒫𝒵[𝕋] 𝕋 := OfInterval.polyIndep
    (Layer.linear (S := 𝒫𝒵[𝕋]) W b).TracksPoly
      fun x => toRealMat W *ᵥ x + toRealVec b := by -- --- PROOF ---
  intro X
  -- the bias is the box's point, whatever the point of the set
  have h := PolyZonotope.tracks_mtimes_plus W (Interval.point b) X
    (f := fun x => toRealMat W *ᵥ x + toRealVec b) (fun x _ => by
      convert Interval.mem_point b using 1
      funext i
      simp; rfl)
  -- the layer is this sum, stored
  letI : OfInterval 𝒫𝒵[𝕋] 𝕋 := OfInterval.polyIndep
  have e : (Layer.linear (S := 𝒫𝒵[𝕋]) W b).enclose X = (PolyZonotope.mtimes W X).plus
      (Interval.point b).zonotope.ofIndep := by
    change ((PolyZonotope.mtimes _ X).materialise.plus _).materialise = _
    rw [PolyZonotope.materialise_eq, PolyZonotope.materialise_eq]
    rfl
  rw [e]
  exact h

/-- The tanh layer at the exact regression error, the sigmoid's read through `tanh_eq_sigmoid`. -/
private theorem aux_tanhRegressionExact_tracksPoly (k : ℕ) :
    letI : OfInterval 𝒫𝒵[𝕋] 𝕋 := OfInterval.polyIndep
    (Layer.tanhRegressionExact (𝕋 := 𝕋) (S := 𝒫𝒵[𝕋]) (n := n) k).TracksPoly
      fun x i => Real.tanh (x i) :=
  Layer.activationGI_tracksPoly (Relaxation.ofAffineConj_encloses
    (sigmoidRegressionExactRelaxation_encloses k) doubleRounding_encloses doubleRounding_encloses
    (by norm_num) (by norm_num)
    (fun t => by rw [toReal_neg, toReal_one, Real.tanh_eq_sigmoid]; ring))

/-- One layer tracks its function. -/
private theorem aux_layer_tracksPoly (L : ControlLayer 𝕋 n m) : -- --- CONCL ---
    letI : OfInterval 𝒫𝒵[𝕋] 𝕋 := OfInterval.polyIndep
    (L.propagate (S := 𝒫𝒵[𝕋])).TracksPoly L.eval := by -- --- PROOF ---
  cases L with
  | linear W b => exact aux_linear_tracksPoly W b
  | relu => exact Layer.activationGI_tracksPoly (reluRelaxation_encloses _)
  | leakyRelu α hα =>
    exact Layer.activationGI_tracksPoly
      (leakyReluRelaxation_encloses α ((toReal_le_of_le hα).trans_eq toReal_one) _)
  | sigmoid rule k =>
    cases rule
    · exact Layer.activationGI_tracksPoly (sigmoidSinghRelaxation_encloses k)
    · exact Layer.activationGI_tracksPoly (sigmoidRelaxation_encloses k)
    · exact Layer.activationGI_tracksPoly (sigmoidRegressionRelaxation_encloses k)
    · exact Layer.activationGI_tracksPoly (sigmoidRegressionExactRelaxation_encloses k)
  | tanh rule k =>
    cases rule
    · exact Layer.activationGI_tracksPoly (tanhSinghRelaxation_encloses k)
    · exact Layer.activationGI_tracksPoly (tanhRelaxation_encloses k)
    · exact Layer.activationGI_tracksPoly (tanhRegressionRelaxation_encloses k)
    · exact aux_tanhRegressionExact_tracksPoly k


-- =======================================  MAIN THEOREM  ======================================= --

theorem ControlNet.enclosePoly_tracks (N : ControlNet 𝕋 n m)
    (X : PolyZonotope (Vec 𝕋 n)) : -- --- CONCL ---
    X.Tracks (N.enclosePoly X) N.eval := by -- --- PROOF ---
  induction N with
  | nil => exact ⟨rfl, le_rfl, fun a β x ha hx => ⟨a, β, ha, fun _ => rfl, fun _ => rfl, hx⟩⟩
  | cons L rest ih =>
    refine (ih _).trans ?_
    rw [PolyZonotope.materialise_eq]
    exact (aux_layer_tracksPoly L X).dropZeroIndepFrom

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
