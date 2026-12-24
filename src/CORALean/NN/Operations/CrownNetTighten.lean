module

public import CORALean.NN.Operations.CrownNetAlphaBound
public import CORALean.NN.Operations.CrownNetReads
public import CORALean.NN.Operations.CrownNetWindowBounds
public import CORALean.Global.LinProg.Certify.Operations.Basic
public import CORALean.Global.StepOf

@[expose] public section

/-!
# CROWN's bounds of the layers' inputs

CORA.cpp's `priv_crown_bounds`: layer by layer, the bounds of the ReLUs' inputs are cut by the
backward bounds of the unit rows `e_i` and `-e_i` through the layers before, at the bounds cut so
far and at the best slopes of an ascent; only a neuron that crosses zero is bounded, and none of the
first ReLU layer, whose bounds are exact. A neuron whose bounds turn empty by rounding keeps its
own. With `windows` (`relu_bab_crown_windows`) a neuron's backward pass runs on its receptive field
(`CrownNet.reads`, `CrownNet.windowBounds`), with the same sums in the same order.

## Inputs
* `F` – the recorded chain, its activations ReLUs
* `x` – the box's center
* `r` – the box's radius
* `o` – Adam's numbers
* `steps` – the steps of the ascent
* `step` – Adam's step
* `windows` – whether each neuron is bounded on its window

## Output
* the chain with the bounds cut, and CROWN's lines there
-/

-- Authors:       Claude Opus 5.6, Claude Sonnet 5.6
-- Written:       21-December-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n k : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The chain `F` and then `G`. -/
@[step_of CrownNet.tighten]
def CrownNet.step_append {n m k : ℕ} : CrownNet 𝕋 n m → CrownNet 𝕋 m k → CrownNet 𝕋 n k
  | .nil, G => G
  | .linear W b rest, G => .linear W b (rest.step_append G)
  | .act p l u sl bl su bu rest, G => .act p l u sl bl su bu (rest.step_append G)
  | .split m rest, G => .split m (rest.step_append G)

/-- The unit row of entry `i`, times `a`. -/
@[step_of CrownNet.tighten]
def CrownNet.step_unit (a : 𝕋) {n : ℕ} (i : Fin n) : Vec 𝕋 n := fun j => if j = i then a else zero

/-- CROWN's bounds of output `i` of `pre` on its window, none if there is none. -/
@[step_of CrownNet.tighten]
def CrownNet.step_window [SoundFloatArithmetic 𝕋] (x r : Vec 𝕋 n)
    (o : SetBasedNet.AdamOptions 𝕋) (steps : ℕ) (step : 𝕋) {m : ℕ} (pre : CrownNet 𝕋 n m) (i : Fin
        m) : Option (𝕋 × 𝕋) :=
  let w := pre.reads #[some i.val]
  (pre.windowBounds x r o steps step w.1 w.2).bind fun L =>
    (L.find? fun b => b.1 == some i.val).map (·.2)

/-- The window's bound `a`, or `c` where it overflowed or is NaN. -/
@[step_of CrownNet.tighten]
def CrownNet.step_finite (a c : 𝕋) : 𝕋 :=
  if LinProg.isFiniteBound a then a else c

/-- The bounds `l`, `u` of the outputs of `pre`, cut by CROWN's bounds where they cross zero. -/
@[step_of CrownNet.tighten]
def CrownNet.step_cut [SoundFloatArithmetic 𝕋] (x r : Vec 𝕋 n)
    (o : SetBasedNet.AdamOptions 𝕋) (steps : ℕ) (step : 𝕋) (windows : Bool) {m : ℕ} (pre : CrownNet
        𝕋 n m) (p : Fin m → Bool) (l u : Vec 𝕋 m) : Vector (𝕋 × 𝕋) m :=
  Vector.ofFn fun i =>
    if !p i && ltStrict (l i) zero && ltStrict zero (u i) then
      -- on the neuron's window, else on the whole layers
      let B := match if windows then CrownNet.step_window x r o steps step pre i else none with
        | some b => (CrownNet.step_finite b.1 (l i), CrownNet.step_finite b.2 (u i))
        | none => (pre.alphaBound (CrownNet.step_unit one i) x r o steps step,
          neg (pre.alphaBound (CrownNet.step_unit (neg one) i) x r o steps step))
      let lo := maximum (l i) B.1
      let up := minimum (u i) B.2
      if le lo up then (lo, up) else (l i, u i)
    else (l i, u i)

/-- The layers `F` after `pre`, their bounds cut; `earlier`: whether a ReLU came before. -/
@[step_of CrownNet.tighten]
def CrownNet.step_layers [SoundFloatArithmetic 𝕋] (x r : Vec 𝕋 n)
    (o : SetBasedNet.AdamOptions 𝕋) (steps : ℕ) (step : 𝕋) (windows earlier : Bool) {m k : ℕ} (pre :
        CrownNet 𝕋 n m) : CrownNet 𝕋 m k → CrownNet 𝕋 m k
  | .nil => .nil
  | .linear W b rest =>
    .linear W b (CrownNet.step_layers x r o steps step windows earlier
      (pre.step_append (.linear W b .nil)) rest)
  | .split m rest => .split m (CrownNet.step_layers x r o steps step windows earlier pre rest)
  | .act p l u _ _ _ _ rest =>
    -- 1. the bounds of the layer's inputs through the layers before
    let I := if earlier then CrownNet.step_cut x r o steps step windows pre p l u else
      Vector.ofFn fun i => (l i, u i)
    -- 2. CROWN's lines there
    let lines := Vector.ofFn fun i => crownNeuronLines (p i) none (I.get i).1 (I.get i).2
    let act {k : ℕ} (G : CrownNet 𝕋 _ k) : CrownNet 𝕋 _ k :=
      .act p (fun i => (I.get i).1) (fun i => (I.get i).2) (fun i => (lines.get i).1)
        (fun i => (lines.get i).2.1) (fun i => (lines.get i).2.2.1)
        (fun i => (lines.get i).2.2.2) G
    act (CrownNet.step_layers x r o steps step windows true (pre.step_append (act .nil)) rest)


-- =====================================  MAIN DEFINITION  ====================================== --

def CrownNet.tighten [SoundFloatArithmetic 𝕋] (F : CrownNet 𝕋 n k) (x r : Vec 𝕋 n)
    (o : SetBasedNet.AdamOptions 𝕋) (steps : ℕ) (step : 𝕋) (windows : Bool := false) :
    CrownNet 𝕋 n k :=
  CrownNet.step_layers x r o steps step windows false .nil F

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
