module

public import CORALean.Global.Float.FloatOps
public import CORALean.Global.MatVec
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `LinearSys.outputStates`, the states that the outputs can see

For `ẋ = A x + B u` and the rows `C_s C x`: the states that a row reads, those that the derivative
of one of these reads, and so on through the nonzeros of `A`. No other state has any effect on a
row, so the rows of the system with these states alone are the same
(`LinearSys.verifySupportReducedFloat_sound`). A growing state that no row sees otherwise spoils
every error bound of a verification.

The states are collected in `n` rounds. All of them are returned if a round more would add one,
which `n` rounds exclude; so the theorems need no count.

## Inputs
* `A` – float system matrix
* `Cs` – float rows of the halfspaces in the output
* `Cm` – float output matrix

## Output
* the numbers of the states, increasing
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n p r : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- Whether an entry is certainly zero. -/
@[step_of LinearSys.outputStates]
def LinearSys.step_entryIsZero (x : 𝕋) : Bool := le x zero && le zero x

/-- The states of `K` and those that their derivatives read. -/
@[step_of LinearSys.outputStates]
def LinearSys.step_outputRound (A : Mat 𝕋 n n) (K : Vector Bool n) : Vector Bool n :=
  Vector.ofFn fun i => K[i] ||
    (List.finRange n).any fun k => K[k] && !LinearSys.step_entryIsZero (A k i)


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The states that the rows `C_s C x` can see, in increasing order. -/
def LinearSys.outputStates (A : Mat 𝕋 n n) (Cs : Mat 𝕋 r p) (Cm : Mat 𝕋 p n) : List (Fin n) :=
  -- 1. the states a row reads
  let K₀ : Vector Bool n := Vector.ofFn fun i => (List.finRange r).any fun q =>
    (List.finRange p).any fun j =>
      !LinearSys.step_entryIsZero (Cs q j) && !LinearSys.step_entryIsZero (Cm j i)
  -- 2. the states that these read, `n` times
  let K := (LinearSys.step_outputRound A)^[n] K₀
  -- 3. all states if the set still grows
  let closed := (List.finRange n).all fun i => (LinearSys.step_outputRound A K)[i] == K[i]
  let read := (List.finRange n).all fun i => !K₀[i] || K[i]
  if closed && read then (List.finRange n).filter fun i => K[i] else List.finRange n

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
