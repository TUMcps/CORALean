module

public import CORALean.NN.Definitions.CrownNetFloat
public import CORALean.Global.StepOf

@[expose] public section

/-!
# The gradients of CROWN's backward bound

The reverse of CORA.cpp's `priv_backward_lower`: the row back to the inputs, the corner of the box
where the bound is attained, and the corner forward through the lines that the row reads. The
derivative in a crossing neuron's lower slope is its input there times the positive part of its row
entry, that in a split's multiplier its input there times the split's sign. Only tuning and
branching: no bound rests on it.

## Inputs
* `F` – the chain
* `Λ` – the row on the outputs
* `x` – the box's center
* `r` – the box's radius

## Output
* the corner, and per ReLU layer the gradient of the lower slopes, the layer's input at the corner
  and the loss of the upper lines' offsets
-/

-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n k : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The row `Λ` back to the inputs of the chain, and what the layers give for an input. -/
@[step_of CrownNet.sweep]
def CrownNet.step_back {n k : ℕ} : CrownNet 𝕋 n k → Vec 𝕋 k →
    Vector 𝕋 n × (Vector 𝕋 n → List (Array 𝕋 × Array 𝕋 × Array 𝕋))
  | .nil, Λ => (Vector.ofFn Λ, fun _ => [])
  | .linear W b rest, Λ =>
    let (ν, next) := rest.step_back Λ
    -- the row through `Wᵀ`; the point through `W x + b`
    (Vector.ofFn fun j => dotUp (fun i => ν.get i) fun i => W i j,
      fun x => next (Vector.ofFn fun i => addUp (dotUp (fun j => x.get j) (W i)) (b i)))
  | .act p l u sl bl su bu rest, Λ =>
    let (ν, next) := rest.step_back Λ
    let pos (i : Fin _) : 𝕋 := maximum (ν.get i) zero
    let neg' (i : Fin _) : 𝕋 := minimum (ν.get i) zero
    -- the row through its lines; the point through the lines the row reads
    (Vector.ofFn fun i => addUp (mulUp (pos i) (sl i)) (mulUp (neg' i) (su i)),
      fun x => (Array.ofFn fun i =>
          if !p i && ltStrict zero (u i) && ltStrict (l i) zero then mulUp (x.get i) (pos i)
            else zero,
          x.toArray, Array.ofFn fun i => mulUp (neg (neg' i)) (bu i)) ::
        next (Vector.ofFn fun i => if p i then x.get i else
          if ltStrict zero (ν.get i) then addUp (mulUp (x.get i) (sl i)) (bl i) else
            if ltStrict (ν.get i) zero then addUp (mulUp (x.get i) (su i)) (bu i) else zero))
  | .split m rest, Λ =>
    let (ν, next) := rest.step_back Λ
    (Vector.ofFn fun i => addUp (ν.get i) (m i), next)


-- =====================================  MAIN DEFINITION  ====================================== --

def CrownNet.sweep (F : CrownNet 𝕋 n k) (Λ : Vec 𝕋 k) (x r : Vec 𝕋 n) :
    Vector 𝕋 n × List (Array 𝕋 × Array 𝕋 × Array 𝕋) :=
  -- 1. the row on the inputs, and the corner `x - sign(μ) r`
  let (μ, forward) := F.step_back Λ
  let corner := Vector.ofFn fun j => subUp (x j) (mulUp (if ltStrict zero (μ.get j) then one else
    if ltStrict (μ.get j) zero then neg one else zero) (r j))
  -- 2. the corner through the layers
  (corner, forward corner)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
