module

public import CORALean.NN.Definitions.FrozenNet
public import CORALean.NN.Operations.CrownNetEncloseAct
public import CORALean.NN.Layers.Operations.CrownNeuronLines
public import CORALean.Global.StepOf

@[expose] public section

/-!
# The frozen zonotope of a recorded chain

The pass of `CrownNet.enclose` once, which keeps per ReLU layer the bounds of its lines and the
affine forms of its crossing neurons over the factors: CORA.cpp's `ZonoNet::forward` with a record,
and its `priv_split_table`.

## Inputs
* `n` – the inputs of the chain
* `k` – its outputs
* `F` – the recorded chain, its activations ReLUs
* `s` – the neurons whose errors get a generator, one entry per ReLU layer; all where it ends
* `Z` – the set of the inputs

## Output
* the chain at the bounds of the pass, the zonotope of the outputs, and the neurons
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The largest absolute value in the box `I` at `i`. -/
@[step_of CrownNet.freeze]
def CrownNet.step_radius {m : ℕ} (I : Interval (Vec 𝕋 m)) (i : Fin m) : 𝕋 :=
  maximum (I.sup i) (neg (I.inf i))

/-- Neuron `i` between the sets `V` before and `Y` after its ReLU, with the bounds `I`. -/
@[step_of CrownNet.freeze]
def CrownNet.step_neuron {m : ℕ} (I : Interval (Vec 𝕋 m)) (V Y : Zonotope (Vec 𝕋 m))
    (i : Fin m) : FactorNeuron 𝕋 where
  rowIn := Array.ofFn fun g => V.G g i
  cIn := V.c i
  rIn := CrownNet.step_radius V.I_error i
  -- after the ReLU
  rowOut := Array.ofFn fun g => Y.G g i
  cOut := Y.c i
  rOut := CrownNet.step_radius Y.I_error i
  l := I.inf i
  u := I.sup i


-- =====================================  MAIN DEFINITION  ====================================== --

def CrownNet.freeze {n k : ℕ} (F : CrownNet 𝕋 n k) (s : List (GraphSlots 𝕋))
    (Z : Zonotope (Vec 𝕋 n)) : FrozenNet 𝕋 n k :=
  match F with
  | .nil => ⟨.nil, Z, []⟩
  | .linear W b rest =>
    let R := rest.freeze s (ReluLayer.encloseLayer ⟨_, _, W, b, false, fun _ => false⟩ .all #[] Z)
    ⟨.linear W b R.net, R.set, R.neurons⟩
  | .split m rest =>
    let R := rest.freeze s Z
    ⟨.split m R.net, R.set, R.neurons⟩
  | .act p l u _ _ _ _ rest =>
    let (I, Y) := CrownNet.encloseAct p l u (s.headD .all) Z
    let R := rest.freeze s.tail Y
    -- CROWN's lines at the bounds, and the neurons that cross zero there
    let lines := Vector.ofFn fun i => crownNeuronLines (p i) none (I.inf i) (I.sup i)
    ⟨.act p I.inf I.sup (fun i => (lines.get i).1) (fun i => (lines.get i).2.1)
      (fun i => (lines.get i).2.2.1) (fun i => (lines.get i).2.2.2) R.net, R.set,
      (Array.ofFn fun i => if !p i && ltStrict (I.inf i) zero && ltStrict zero (I.sup i) then
        some (CrownNet.step_neuron I Z Y i) else none) :: R.neurons⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
