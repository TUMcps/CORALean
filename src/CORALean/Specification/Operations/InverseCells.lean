module

public import CORALean.Specification.Operations.FarkasEmpty
public import Mathlib.Data.List.Sublists
public import CORALean.Global.StepOf
public import CORALean.Global.Float.SoundFloatArithmetic

@[expose] public section

/-!
# The unsafe sets that cover the complement of a union of polytopes

`@specification/inverse.m` for several unsafe sets: every cell takes from each set the opposite
of one of its halfspaces, `-aᵀx ≤ -b - eps`. A cell that a checked Farkas certificate proves
empty is left out. The certificate is searched by exact elimination over at most `n + 1` rows;
the search needs no proof, only what `farkasEmpty` accepts is dropped.

## Inputs
* `eps` – how far the opposite halfspace is moved off the boundary
* `sets` – the rows `(a, b)` of each unsafe set

## Output
* the rows of each cell, the first set varying slowest
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- One solution of the linear system `M y = e` over ℚ by elimination, the free variables `0`. -/
@[step_of Specification.inverseCells]
def step_solveRat (k : ℕ) (M : List (List ℚ × ℚ)) : Option (List ℚ) :=
  let step := fun (s : List (ℕ × List ℚ × ℚ) × List (List ℚ × ℚ)) (col : ℕ) =>
    match s.2.find? fun r => r.1.getD col 0 != 0 with
    | none => s
    | some piv =>
      let p := piv.1.getD col 0
      let pr := (piv.1.map (· / p), piv.2 / p)
      let cancel := fun (r : List ℚ × ℚ) =>
        let f := r.1.getD col 0
        (List.zipWith (fun a b => a - f * b) r.1 pr.1, r.2 - f * pr.2)
      ((col, pr) :: s.1.map fun q => (q.1, cancel q.2), (s.2.erase piv).map cancel)
  let out := (List.range k).foldl step ([], M)
  if out.2.all (fun r => r.2 == 0) then
    some ((List.range k).map fun col => (out.1.lookup col).elim 0 (·.2))
  else none

/-- Whether some at most `n + 1` rows carry a certificate that `farkasEmpty` accepts. -/
@[step_of Specification.inverseCells]
def step_certified (rows : List ((Fin n → 𝕋) × 𝕋)) : Bool :=
  (List.range' 1 (n + 1)).any fun size => ((List.range rows.length).sublistsLen size).any fun S =>
    let sel := S.filterMap (rows[·]?)
    -- `∑ yₖ aₖ = 0`, `∑ yₖ = 1`
    let eqs := (List.finRange n).map (fun i => (sel.map fun r => ToRat.toRat (r.1 i), (0 : ℚ)))
      ++ [(sel.map fun _ => (1 : ℚ), 1)]
    (step_solveRat sel.length eqs).any fun y => farkasEmpty sel y

/-- The opposite of the halfspace `aᵀx ≤ b`, moved off the boundary by `eps`, rounded up. -/
@[step_of Specification.inverseCells]
def step_opposite (eps : 𝕋) (r : (Fin n → 𝕋) × 𝕋) : (Fin n → 𝕋) × 𝕋 :=
  (-r.1, subUp (neg r.2) eps)


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The cells of the complement of the union of the sets, without the certified empty ones. -/
def Specification.inverseCells (eps : 𝕋) (sets : List (List ((Fin n → 𝕋) × 𝕋))) :
    List (List ((Fin n → 𝕋) × 𝕋)) :=
  sets.foldl (fun cells S => cells.flatMap fun cell => S.filterMap fun r =>
    let next := cell ++ [step_opposite eps r]
    if step_certified next then none else some next) [[]]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
