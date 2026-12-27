module

public import CORALean.ContDynamics.LinearSys.Definitions.VerifyPolytope
public import CORALean.ContDynamics.LinearSys.Definitions.VerifySpecSet
public import CORALean.Global.Float.Sqrt
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `LinearSys.verifyPolytopesFloat`, the safe and the unsafe sets of the search

CORA's `aux_getSetsFromSpec`: every halfspace gets a normal of unit length, and an unsafe set of one
halfspace becomes the safe set of its complement. The verdict is not taken on these sets, whose rows
are rounded, but on the specifications themselves (`LinearSys.verifySpecHoldsFloat`).

## Inputs
* `specs` – float safe and unsafe sets in the output space

## Output
* the safe sets, then the unsafe sets
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {q : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- `s a'y ≤ s b` divided by `‖a‖₂`, the square root by `60` Newton steps if not built in. -/
@[step_of LinearSys.verifyPolytopesFloat]
def LinearSys.step_verifyUnitRowFloat (s : 𝕋) (ab : Vec 𝕋 q × 𝕋) : Vec 𝕋 q × 𝕋 :=
  let norm := sqrtUp 60
    ((List.finRange q).foldl (fun n i => addUp n (mulUp (ab.1 i) (ab.1 i))) zero)
  let a := Array.ofFn fun i => divUp (mulUp s (ab.1 i)) norm
  (fun i => a.getD i zero, divUp (mulUp s ab.2) norm)

/-- The halfspaces of specification `spec`, times `s`, with unit normals. -/
@[step_of LinearSys.verifyPolytopesFloat]
def LinearSys.step_verifyPolytopeFloat (s : 𝕋) (S : LinearSys.VerifySpecSet 𝕋 q) (spec : ℕ) :
    LinearSys.VerifyPolytope 𝕋 q :=
  let rows := S.rows.map (LinearSys.step_verifyUnitRowFloat s)
  let nonzero := rows.map fun ab =>                                    -- entries that are not 0
    (List.finRange q).countP fun i => !(le (ab.1 i) zero && le zero (ab.1 i))
  { rows, spec, axis := rows.length == 1 && nonzero.sum == 1 }


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The safe sets with the complements of the unsafe halfspaces, and the other unsafe sets. -/
def LinearSys.verifyPolytopesFloat (specs : List (LinearSys.VerifySpecSet 𝕋 q)) :
    List (LinearSys.VerifyPolytope 𝕋 q) × List (LinearSys.VerifyPolytope 𝕋 q) :=
  let isSafe := fun S : LinearSys.VerifySpecSet 𝕋 q => S.safe || S.rows.length == 1
  let numbered := specs.zipIdx
  ((numbered.filter fun S => isSafe S.1).map fun S =>
      LinearSys.step_verifyPolytopeFloat (if S.1.safe then one else neg one) S.1 S.2,
    (numbered.filter fun S => !isSafe S.1).map fun S =>
      LinearSys.step_verifyPolytopeFloat one S.1 S.2)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
