import CORALean.Examples.Oracle.Ops.HybridOps

/-!
# Locations, hybrid automata and parametric and noisy linear systems, as constructed

`<class>.build`: the raw fields of one object, the reply the object CORALean builds of them and one
proven evaluation of it, so that a swapped or lost field shows. A location is its linear flow
(`flow`: `A`, `c`), its invariant, and its transitions (`guard`, linear reset `W`, `w`, `target`);
the evaluation is the flow at the point set `X` and every reset of it (`Transition.jumpFloat`). A
parametric system is its matrix zonotope with `B` and `c`, evaluated by its interval matrix. A noisy
system is `A`, `B`, `C`, evaluated by `A X`.

## Inputs
* `dops` – dtype operations
* `cls` – class of the operation
* `name` – name of the operation after the dot, `build`
* `req` – request

## Output
* response fields or an error message
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The location of the object `j` with the value of its flow and of its resets at the point set
`X`. -/
private def aux_location (dops : DtypeOps 𝕋) (j : Json) (X : Json) : Except String Json := do
  let d ← parseLinearSys dops (← field j "flow")
  let dR ← parseZonotopeFixed dops.readExact d.n X
  let invariant ← parseHPolytopeFixed dops.readExact d.n (← field j "invariant")
  -- the transitions, each a polytope guard and a linear reset
  let trans ← (← arrField j "transitions").toList.mapM fun t => do
    checkFields "transition" t ["guard", "W", "w", "target"]
    let guard ← parseHPolytopeFixed dops.readExact d.n (← field t "guard")
    let ⟨r, W⟩ ← parseMatColsFixed dops.readExact d.n (← field t "W")
    let w ← parseVecFixed dops.readExact r (← field t "w")
    let target ← natField t "target"
    if h : r = d.n then
      pure (⟨guard, h ▸ W, h ▸ w, target⟩ :
        Transition (fun k => HPolytope 𝕋 (Vec 𝕋 k)) Nat 𝕋 d.n)
    else throw s!"build: `W` has {r} rows, expected {d.n}"
  -- the location of these fields, and the flow as a reset of the point set
  let loc : Location 𝒵[𝕋] (fun k => HPolytope 𝕋 (Vec 𝕋 k)) Nat 𝕋 d.n :=
    ⟨invariant, d.sys, Zonotope.origin (𝕋 := 𝕋) d.sys.m, Zonotope.origin (𝕋 := 𝕋) d.sys.r, trans⟩
  let flow : Transition (fun k => HPolytope 𝕋 (Vec 𝕋 k)) Nat 𝕋 d.n :=
    ⟨loc.inv, loc.dynamics.A, loc.dynamics.c, 0⟩
  pure (Json.mkObj
    [ ("A", printMat dops.showExact loc.dynamics.A), ("c", printVec dops.showExact loc.dynamics.c),
      ("invariant", printHPolytope dops.showExact loc.inv),
      ("flow", printZonotope dops.showExact (flow.jumpFloat dR)),
      ("transitions", Json.arr (loc.trans.map fun e => Json.mkObj
        [("guard", printHPolytope dops.showExact e.guard), ("W", printMat dops.showExact e.W),
          ("w", printVec dops.showExact e.w), ("target", Lean.toJson e.target),
          ("Z", printZonotope dops.showExact (e.jumpFloat dR))]).toArray) ])


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `<class>.build`, run; `none` for a name this file does not serve. -/
@[noinline, nospecialize]
def handleObjectBuildOp (dops : DtypeOps 𝕋) (cls name : String) (req : Json) : Option Resp :=
  match cls, name with
  | "location", "build" => some (do
      checkFields name req ["location", "X"]
      pure [("location", ← aux_location dops (← field req "location") (← field req "X"))])
  | "hybridAutomaton", "build" => some (do
      checkFields name req ["locations", "X"]
      let X ← field req "X"
      let L ← (← arrField req "locations").mapM fun j => aux_location dops j X
      pure [("locations", Json.arr L)])
  -- the constructed parametric system and the interval matrix of its matrix zonotope
  | "linParamSys", "build" => some (do
      checkFields name req ["mZ", "B", "c"]
      let d ← parseMatZonotope dops.readExact (← field req "mZ")
      let ⟨_, B⟩ ← parseMatRowsFixed dops.readExact d.r (← field req "B")
      let c ← parseVecFixed dops.readExact d.r (← field req "c")
      pure [("mZ", printMatZonotope dops.showExact d.Z), ("B", printMat dops.showExact B),
        ("c", printVec dops.showExact c),
        ("IM", printIntervalMat dops.showExact (Zonotope.matInterval d.Z))])
  -- the matrices of the noisy system and the image of a point set under `A`
  | "linProbSys", "build" => some (do
      checkFields name req ["A", "B", "C", "X"]
      let d ← parseMatDyn dops.readExact (← field req "A")
      if h : d.c = d.r then
        let A : Mat 𝕋 d.r d.r := h ▸ d.M
        let ⟨_, B⟩ ← parseMatRowsFixed dops.readExact d.r (← field req "B")
        let ⟨_, C⟩ ← parseMatRowsFixed dops.readExact d.r (← field req "C")
        let X ← parseZonotopeFixed dops.readExact d.r (← field req "X")
        let image : Transition (fun k => HPolytope 𝕋 (Vec 𝕋 k)) Nat 𝕋 d.r :=
          ⟨HPolytope.fullspace 𝕋 d.r, A, fun _ => FloatOps.zero, 0⟩
        pure [("A", printMat dops.showExact A), ("B", printMat dops.showExact B),
          ("C", printMat dops.showExact C),
          ("Z", printZonotope dops.showExact (image.jumpFloat X))]
      else throw "build: `A` must be square")
  | _, _ => none

/-- Every op of this file, with its class. -/
def objectBuildOpNames : List String :=
  [ "hybridAutomaton.build", "linParamSys.build", "linProbSys.build", "location.build" ]

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
