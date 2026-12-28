module

public import CORALean.DiscrDynamics.MarkovChain.Operations.Basic
public import CORALean.Global.Float.FloatOps
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `convertTransitionMatrix`, generic in the scalar

CORA.cpp's `MarkovChain::joint` (CORA's `@markovchain/convertTransitionMatrix`): the matrices of
the inputs on the pairs of state and input, the input-to-input weights `1 / ((i-j)^2 + gamma)`
normalized by column, as a block for every state, and the sum over the inputs. At `ℝ` these are
`MarkovChain.convertT`, `gammaFull` and `projMat` (`convertFloat_eq`).

## Inputs
* `T` – matrices of the inputs
* `OT` – those over a step
* `g` – gamma

## Output
* `T` and `OT` on the pairs, the weights of the change of the inputs, the sum over the inputs
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {N m : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- `priv_input_change`: the weights, the columns normalized. -/
@[step_of MarkovChain.convertFloat]
def MarkovChain.step_gammaFloat (m : ℕ) (g : 𝕋) (i j : Fin m) : 𝕋 :=
  let count := fun k : ℕ => (List.range k).foldl (fun a _ => addUp a one) (zero : 𝕋)
  -- the weight of a change, the square of the index difference an exact integer
  let w := fun a b : Fin m => divUp one (addUp (count (((a : ℤ) - (b : ℤ)).natAbs ^ 2)) g)
  -- summed from the last entry on, as `sum` of CORA.cpp's lean backend rounds
  divUp (w i j) ((List.finRange m).foldr (fun k acc => addUp (w k j) acc) zero)


-- =====================================  MAIN DEFINITION  ====================================== --

def MarkovChain.convertFloat (T OT : Fin m → Fin N → Fin N → 𝕋) (g : 𝕋) :
    (Fin N × Fin m → Fin N × Fin m → 𝕋) × (Fin N × Fin m → Fin N × Fin m → 𝕋) ×
      (Fin N × Fin m → Fin N × Fin m → 𝕋) × (Fin N → Fin N × Fin m → 𝕋) :=
  -- the matrices of the inputs on the pairs, block diagonal over the inputs
  let pairs := fun (M : Fin m → Fin N → Fin N → 𝕋) (a b : Fin N × Fin m) =>
    if a.2 = b.2 then M a.2 a.1 b.1 else zero
  -- the change of the inputs in every state, and the sum over the inputs
  (pairs T, pairs OT,
    fun a b => if a.1 = b.1 then MarkovChain.step_gammaFloat m g a.2 b.2 else zero,
    fun s b => if b.1 = s then one else zero)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
