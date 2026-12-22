module

public import CORALean.NN.Definitions.ReluLayerFloat
public import CORALean.NN.Definitions.SetBasedNetSplit
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `ReluLayer.hold`: a chain on remembered sides of its neurons

The chain of layers with the neurons of `σ` held on their sides of zero: one held at least zero is
carried on as it is, as `ReLU(x) = x` there; one held at most zero gets a zero row, as `ReLU(x) = 0`
there. At every input on the sides this is the same network (`ReluLayer.hold_chainReal`), so what
holds of any chain holds of the clamped one. CORA clamps the neuron's bounds instead
(`aux_setLayerBoundsFromPreviousSplits`), with the same lines wherever the neuron crosses zero.

## Inputs
* `L` – the layers
* `σ` – the sides, each its ReLU layer, its neuron, and whether at least zero

## Output
* the layers with the neurons held
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The layer with its neurons on the sides `S`: neuron, and whether at least zero. -/
@[step_of ReluLayer.hold]
def ReluLayer.step_holdLayer (L : ReluLayer 𝕋) (S : List (ℕ × Bool)) : ReluLayer 𝕋 :=
  -- the neurons at most zero
  let out : Vector Bool L.m := Vector.ofFn fun i => !L.pass i && S.contains (i.val, false)
  let on : Vector Bool L.m := Vector.ofFn fun i => L.pass i || S.contains (i.val, true)
  ⟨L.m, L.c, fun i => if out.get i then fun _ => zero else L.W i,
    fun i => if out.get i then zero else L.b i, L.relu, fun i => on.get i⟩


-- =====================================  MAIN DEFINITION  ====================================== --

def ReluLayer.hold (L : List (ReluLayer 𝕋)) (σ : List SetBasedNet.Side) : List (ReluLayer 𝕋) :=
  match L with
  | [] => []
  | L :: rest =>
    if σ.isEmpty then L :: rest else
    if L.relu then
      L.step_holdLayer (σ.filterMap fun a => if a.1 = 0 then some a.2 else none) ::
        ReluLayer.hold rest (σ.filterMap fun a => if a.1 = 0 then none else some (a.1 - 1, a.2))
    else L :: ReluLayer.hold rest σ

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
