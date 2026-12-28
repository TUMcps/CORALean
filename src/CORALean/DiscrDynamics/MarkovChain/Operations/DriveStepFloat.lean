module

public import CORALean.Global.Float.FloatOps
public import CORALean.Global.StepOf
public import Mathlib.Data.List.FinRange

@[expose] public section

/-!
# One step of the states and then of the inputs of a driven Markov chain

One step of CORA.cpp's `MarkovChain::simulate`, generic in the scalar. `p s u` is the probability of
the state `s` with the input `u`. The states move by the matrix of their input, at the end of the
step (`T`) and over it (`OT`). Then the inputs change: in every state the input `u` takes the share
`min (f u + rest) (l s u)`, the shares of the inputs after it that exceeded their limits passed on
to the ones before (from the last input down); with the weights `W` of a change, the new probability
is `shares s i * Σ_j (end s j / max (Σ_k shares s k * W k j) tiny) * W i j`. Every sum of a product
of matrices runs from the last term on, the matrices of the inputs from the first.

## Inputs
* `tiny` – bound that keeps a denominator off zero
* `T` – per input, the matrix at the end of the step
* `OT` – per input, the matrix over the step
* `W` – weights of the change of the inputs
* `f` – share of every input of a free driver
* `l` – largest share of every input in every state
* `p` – probabilities at the start

## Output
* probabilities over the step and at its end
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

/-- The states of every input move. -/
@[step_of MarkovChain.driveStepFloat]
def MarkovChain.step_moveFloat (M : Fin m → Fin N → Fin N → 𝕋) (p : Fin N → Fin m → 𝕋) :
    Vector (Vector 𝕋 m) N :=
  -- row by row from the first entry, as the sparse product of CORA.cpp sums
  Vector.ofFn fun s => Vector.ofFn fun u =>
    (List.finRange N).foldl (fun sum j => addUp sum (mulUp (M u s j) (p j u))) zero

/-- The shares of the inputs of one state: what exceeds a limit passes to the input before. -/
@[step_of MarkovChain.driveStepFloat]
def MarkovChain.step_sharesFloat (f l : Fin m → 𝕋) : Vector 𝕋 m :=
  ((List.finRange m).foldr (fun u acc =>
    let wanted := addUp (f u) acc.1
    let share := minimum wanted (l u)
    (addUp wanted (neg share), acc.2.set u.val share u.isLt))
    ((zero : 𝕋), Vector.replicate m zero)).2


-- =====================================  MAIN DEFINITION  ====================================== --

def MarkovChain.driveStepFloat (tiny : 𝕋) (T OT : Fin m → Fin N → Fin N → 𝕋)
    (W : Fin m → Fin m → 𝕋) (f : Fin m → 𝕋) (l : Fin N → Fin m → 𝕋) (p : Fin N → Fin m → 𝕋) :
    Vector (Vector 𝕋 m) N × Vector (Vector 𝕋 m) N :=
  let sum := fun g : Fin m → 𝕋 => (List.finRange m).foldr (fun k acc => addUp (g k) acc) zero
  -- the states move, to the end and over the step
  let moved := MarkovChain.step_moveFloat T p
  -- then the inputs change in every state
  let next := Vector.ofFn fun s : Fin N =>
    let shares := MarkovChain.step_sharesFloat f (l s)
    let scaled := Vector.ofFn fun j : Fin m =>
      divUp moved[s][j] (maximum (sum fun k => mulUp shares[k] (W k j)) tiny)
    Vector.ofFn fun i : Fin m => mulUp shares[i] (sum fun j => mulUp scaled[j] (W i j))
  (MarkovChain.step_moveFloat OT p, next)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
