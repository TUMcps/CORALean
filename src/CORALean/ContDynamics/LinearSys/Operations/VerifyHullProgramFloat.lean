module

public import CORALean.ContDynamics.LinearSys.Definitions.VerifyPolytope
public import CORALean.ContDynamics.LinearSys.Operations.Basic
public import CORALean.Global.LinProg.Certify.Definitions.IndexedProgram

@[expose] public section

/-!
# `LinearSys.verifyHullProgramFloat`, the least coordinate of a zonotope's points in a polytope

The rows and variables stand in CORA.cpp's order. What the program means over ℝ is
`LinearSys.verifyHullProgramFloat_meaning`.

## Inputs
* `Z` – float zonotope with a box, the output set of a step
* `P` – halfspaces of a specification
* `d` – coordinate
* `s` – float sign, `-1` for the largest

## Output
* the program over the factors
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {q : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `min s e_d'G β` over the points `c + G β` of the zonotope in the polytope. -/
def LinearSys.verifyHullProgramFloat (Z : LinearSys.VerifyZono 𝕋 q)
    (P : LinearSys.VerifyPolytope 𝕋 q) (d : Fin q) (s : 𝕋) :
    IndexedProgram 𝕋 (Fin Z.generators.length) :=
  let gs := Z.generators.toArray
  { n := _, order := Equiv.refl _, cost := fun j => mulUp s (gs[j] d),
    ineq := P.rows.map fun ab => (fun j => LinearSys.verifyDotFloat ab.1 gs[j],
      subUp ab.2 (LinearSys.verifyDotFloat ab.1 Z.c)),
    eq := [], lower := fun _ => some (neg one), upper := fun _ => some one }

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
