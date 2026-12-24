module

public import CORALean.NN.Theorems.GraphActImagesTotal
public import CORALean.NN.Operations.ActNetLayerNet
public import CORALean.NN.Theorems.GraphNetRunTotal
public import CORALean.NN.Theorems.EvaluateGraphContainsAt

@[expose] public section

/-!
# One layer of a chain encloses its real layer and keeps the input's weights

The zonotope of `ActNet.layerNet` holds `σ (W z + b)` at the weights of the input, where `σ` is the
activation that the relaxation encloses, or the identity without one.

## Inputs
* `n` – the inputs of the layer
* `m` – its neurons
* `W` – the weights
* `b` – the offsets
* `R` – the relaxation, none for the identity
* `σ` – the real activation
* `X` – the input set
* `β` – the weights of the input
* `z` – the layer's input vector

## Hypotheses
* `hR` – a relaxation encloses `σ`
* `hn` – without one `σ` is the identity
* `hβ` – the weights lie in `[-1, 1]`
* `hz` – `X` holds `z` at them

## Conclusion
* the layer's zonotope holds `σ (W z + b)` at weights that start with `β`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =======================================  MAIN THEOREM  ======================================= --

theorem ActNet.layerNet_containsAt {n m : ℕ} (W : Mat 𝕋 m n) (b : Vec 𝕋 m)
    (R : Option (Relaxation 𝕋)) (σ : ℝ → ℝ) (hR : ∀ r, R = some r → r.Encloses σ)
    (hn : R = none → ∀ x, σ x = x) (X : Zonotope (Vec 𝕋 n)) {β : ℕ → ℝ} {z : Vec ℝ n}
    (hβ : ∀ j, |β j| ≤ 1) (hz : X.ContainsAt (fun j => β j.1) z) : -- --- CONCL ---
    let Y := (ActNet.layerNet W b R).evaluateGraph X
    X.h ≤ Y.h ∧ ∃ β' : ℕ → ℝ, (∀ j, |β' j| ≤ 1) ∧ (∀ j < X.h, β' j = β j) ∧
      Y.ContainsAt (fun j => β' j.1)
        fun i => σ (∑ j, toReal (W i j) * z j + toReal (b i)) := by -- --- PROOF ---
  -- the float layer and its real one
  obtain ⟨a, ha, hav⟩ : ∃ a : Real.GraphAct m,
      (R.elim (GraphAct.identity (𝕋 := 𝕋)) fun r => .elementwise (fun _ => r) .all).Images a ∧
        ∀ v : Vec ℝ m, a.apply v = fun i => σ (v i) := by
    cases R with
    | none => exact ⟨.identity, .identity, fun v => funext fun i => (hn rfl (v i)).symm⟩
    | some r => exact ⟨.elementwise fun _ => σ, GraphAct.images_total .all fun _ => hR r rfl,
      fun _ => rfl⟩
  let L : GraphLayer 𝕋 [n] m := ⟨⟨0, Nat.zero_lt_one⟩, W, b, [],
    R.elim .identity fun r => .elementwise (fun _ => r) .all⟩
  obtain ⟨hh, β', hβ', hag, hmem⟩ :=
    GraphNet.evaluateGraph_containsAt (GraphNet.Images.layer (L := L) ha .done) X hβ hz
      (GraphNet.run_total _ X
        ⟨by cases R <;> simp [L, GraphAct.IsTotal], trivial⟩)
  -- the exact network at `z` is the layer's map
  have hv : (fun i => ∑ j, toReal (W i j) * z j + toReal (b i)) =
      (L.toReal a).preact (GraphEnv.cons z fun i => i.elim0) := by
    funext i
    simp only [Real.GraphLayer.preact, GraphLayer.toReal, L, List.map_nil, List.sum_nil, add_zero]
    rfl
  refine ⟨hh, β', hβ', hag, ?_⟩
  rw [show (fun i => σ (∑ j, toReal (W i j) * z j + toReal (b i))) =
    a.apply fun i => ∑ j, toReal (W i j) * z j + toReal (b i) from (hav _).symm, hv]
  exact hmem

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
