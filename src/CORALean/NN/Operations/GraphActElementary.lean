module

public import CORALean.NN.Definitions.GraphElementary
public import CORALean.NN.Definitions.GraphNetFloat
public import CORALean.NN.Layers.Operations.ExpChordRelaxation
public import CORALean.NN.Layers.Operations.ReciprocalRelaxation
public import CORALean.NN.Layers.Operations.CubeRelaxation
public import CORALean.NN.Layers.Operations.InverseRelaxation
public import CORALean.NN.Layers.Operations.ReluRelaxation
public import CORALean.NN.Layers.Operations.ReluSlope
public import CORALean.Global.Float.Exp

@[expose] public section

/-!
# An elementary activation of a graph network

CORA.cpp's line of the activation per neuron, with what `ZonoNet::forward` adds around it: a rising
activation (`exp`, `x³`, ReLU) gives the box of its outputs from the box of its inputs
(`aux_range`), a layer with `reads` cuts its inputs' box to the image of its source's
(`aux_box_image`), and `dom` holds the boxes on which the line is sound: `exp`'s upper bounds at
most `2^k / 2`, `1 / x`'s lower bounds above zero.

## Inputs
* `m` – the neurons
* `f` – the activation
* `p` – the steps of the roots of the lines
* `τ` – the least width the chord of `exp` divides by
* `w` – the margin of the line
* `reads` – the share of the source's box, none if the layer reads none
* `slots` – the neurons whose errors get a generator

## Output
* the activation of a graph layer
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- `2ᵏ⁻¹`, rounded down: the largest argument `expUp k` bounds. -/
@[step_of GraphAct.elementary]
def GraphAct.step_expBound (k : ℕ) : 𝕋 := (fun x => addDown x x)^[k - 1] one

/-- The line of the activation. -/
@[step_of GraphAct.elementary]
def GraphAct.step_line (p : ℕ) (τ w : 𝕋) : GraphElementary → Relaxation 𝕋
  | .exp k => expChordRelaxation k p τ w
  | .reciprocal => reciprocalRelaxation p w
  | .cube => cubeRelaxation p w
  | .inverse => inverseRelaxation p w
  | .relu => reluRelaxation reluSlope

/-- The box of the outputs of a rising activation on the inputs' box. -/
@[step_of GraphAct.elementary]
def GraphAct.step_range {m : ℕ} :
    GraphElementary → Option (Interval (Vec 𝕋 m) → Interval (Vec 𝕋 m))
  | .exp k => some fun I => ⟨fun i => expDown k (I.inf i), fun i => expUp k (I.sup i)⟩
  | .cube => some fun I => ⟨fun i => cubeDown (I.inf i), fun i => cubeUp (I.sup i)⟩
  | .relu => some fun I => ⟨fun i => maximum (I.inf i) zero, fun i => maximum (I.sup i) zero⟩
  | _ => none

/-- Whether the line is sound on every neuron's box. -/
@[step_of GraphAct.elementary]
def GraphAct.step_sound {m : ℕ} : GraphElementary → Interval (Vec 𝕋 m) → Bool
  | .exp k, I => decide (1 ≤ k) &&
      (List.finRange m).all fun i => le (I.sup i) (GraphAct.step_expBound k)
  | .inverse, I => (List.finRange m).all fun i => ltStrict zero (I.inf i)
  | _, _ => true


-- =====================================  MAIN DEFINITION  ====================================== --

def GraphAct.elementary {m : ℕ} (f : GraphElementary) (p : ℕ) (τ w : 𝕋) (reads : Option 𝕋)
    (slots : GraphSlots 𝕋) : GraphAct 𝕋 m :=
  .elementwise (fun _ => GraphAct.step_line p τ w f) slots (GraphAct.step_range f)
    (GraphAct.step_sound f) reads

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
