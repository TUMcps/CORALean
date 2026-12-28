module

public import CORALean.DiscrDynamics.MarkovChain.Operations.Basic
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `stretch`, generic in the scalar

`MarkovChain::stretch` of CORA.cpp (CORA's `@markovchain/stretch`) on the sparse columns, in
CORA.cpp's order of products and sums: column `c` of the longer `T` is `T` applied `factor - 1`
times to column `c`, that of `OT` the mean of `OT Tᵏ` over `k < factor` at state `c`. At `ℝ` these
are `T^factor` and `OT (∑ Tᵏ) / factor` (`stretchFloat_eq`).

## Inputs
* `T` – sparse columns of the matrix at the end of a step
* `OT` – those over the step
* `factor` – number of steps

## Output
* sparse columns of the longer chain
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {N : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- `aux_add_product`: adds `M p` times `s` to the sum, for the columns `M`. -/
@[step_of MarkovChain.stretchFloat]
def MarkovChain.step_addProductFloat (M : Fin N → List (Fin N × 𝕋)) (p : List (Fin N × 𝕋)) (s : 𝕋)
    (sum : Vector 𝕋 N) : Vector 𝕋 N :=
  p.foldl (fun sum e => (M e.1).foldl (fun sum f =>
    sum.set f.1.val (addUp sum[f.1.val] (mulUp (mulUp s f.2) e.2)) f.1.isLt) sum) sum

/-- `aux_steps`: `Mᵏ p` for the columns `M`. -/
@[step_of MarkovChain.stretchFloat]
def MarkovChain.step_stepsFloat (M : Fin N → List (Fin N × 𝕋)) (p : List (Fin N × 𝕋)) :
    ℕ → List (Fin N × 𝕋)
  | 0 => p
  | k + 1 =>
    let next := MarkovChain.step_addProductFloat M (MarkovChain.step_stepsFloat M p k) one
      (Vector.replicate N zero)
    MarkovChain.nonzerosFloat fun i => next[i.val]


-- =====================================  MAIN DEFINITION  ====================================== --

def MarkovChain.stretchFloat (T OT : Fin N → List (Fin N × 𝕋)) (factor : ℕ) :
    (Fin N → List (Fin N × 𝕋)) × (Fin N → List (Fin N × 𝕋)) :=
  -- `1.0 / double(factor)`, the count added up exactly
  let w : 𝕋 := divUp one ((List.range factor).foldl (fun a _ => addUp a one) zero)
  -- the columns of T over `factor - 1` steps
  let longer := fun c => MarkovChain.step_stepsFloat T (T c) (factor - 1)
  -- the mean of OT over the steps, nothing for a column without transitions
  let mean := fun c => if (T c).isEmpty then [] else
    let sum := ((List.range factor).foldl (fun (acc : Vector 𝕋 N × List (Fin N × 𝕋)) _ =>
      (MarkovChain.step_addProductFloat OT acc.2 w acc.1, MarkovChain.step_stepsFloat T acc.2 1))
      (Vector.replicate N zero, [(c, one)])).1
    MarkovChain.nonzerosFloat fun i => sum[i.val]
  (longer, mean)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
