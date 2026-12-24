module

public import CORALean.NN.Definitions.CrownNetFloat
public import CORALean.NN.Layers.Definitions.Relaxation
public import CORALean.NN.Layers.Operations.CrownNeuronLines

@[expose] public section

/-!
# One layer of a chain at its lines

The lines of a layer on its inputs' bounds as a chain of one layer: CROWN's for a ReLU, at the lower
slopes `α` where they are given, else the two parallels around the relaxation's line. A carried
entry has the identity for both.

## Inputs
* `p` – the entries carried on
* `R` – the relaxation, none for a ReLU
* `l` – the lower bounds of the inputs
* `u` – the upper bounds of the inputs
* `α` – the lower slopes of the crossing ReLUs, empty for CROWN's

## Output
* the chain of one layer
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def CrownNet.actLayer (p : Fin n → Bool) (R : Option (Relaxation 𝕋)) (l u : Vec 𝕋 n)
    (α : Array 𝕋) : CrownNet 𝕋 n n :=
  let lines : Vector (𝕋 × 𝕋 × 𝕋 × 𝕋) n := Vector.ofFn fun i => match R with
    | none => crownNeuronLines (p i) α[i.val]? (l i) (u i)
    | some R => if p i then (one, zero, one, zero) else
      let s := R.slope (l i) (u i)
      let o := R.offset (l i) (u i)
      let e := R.error (l i) (u i)
      (s, subDown o e, s, addUp o e)
  .act p l u (fun i => (lines.get i).1) (fun i => (lines.get i).2.1)
    (fun i => (lines.get i).2.2.1) (fun i => (lines.get i).2.2.2) .nil

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
