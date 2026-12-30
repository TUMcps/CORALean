import CORALean.Examples.Oracle.Ops.NonlinearSysOps
import CORALean.Examples.Oracle.Ops.PolyZonotopeCodec
import CORALean.Examples.Oracle.Ops.PolyZonotopeHash
import CORALean.Examples.Oracle.Ops.SetCodec
import CORALean.HybridDynamics.Theorems.GuardRegionCutFloatOuter
import CORALean.HybridDynamics.Theorems.GuardRegionInwardFloatSound
import CORALean.HybridDynamics.Theorems.GuardRegionMissFloatSound
import CORALean.HybridDynamics.Theorems.LocationGuardLevelSetFloatOuter

/-!
# Guards and invariants that are level sets: CORA's steps of a nonlinear location

`location.guardInward` is CORA's `checkFlow` for a nonlinear flow, repaired
(`GuardRegion.inwardFloat_sound`), `location.guardCut` the part of a crossing in a level-set guard
(`GuardRegion.cutFloat_outer`), `location.guardMiss` the test that a set stays clear of a guard or
an invariant (`GuardRegion.missFloat_sound`).

## Inputs
* `dops` – dtype operations
* `req` – request

## Output
* response fields or an error message
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


/-- A guard or an invariant of the request `op`: a polytope, or `constraints`, a list of `{f, op}`
with the tree `f` and `op` `"eq"` for `f(x) = 0` or `"le"` for `f(x) ≤ 0`. -/
def parseGuardRegion (dops : DtypeOps 𝕋) (op : String) (n : Nat) (j : Json) :
    Except String (GuardRegion 𝕋 n) := do
  if (fieldOpt j "constraints").isNone then
    pure (.polytope (← parseHPolytopeFixed dops.readExact n j))
  else
    checkFields op j ["constraints"]
    let cs ← (← arrField j "constraints").toList.mapM fun c => do
      checkFields op c ["f", "op"]
      let f ← parseDynExpr dops n 0 (← field c "f")
      match ← strField c "op" with
      | "eq" => pure (f, true)
      | "le" => pure (f, false)
      | s => throw s!"{op}: `op` is \"eq\" or \"le\", not \"{s}\""
    pure (.level cs)


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The sets `R`, polynomial zonotopes of the dimension `n`. -/
private def aux_sets (dops : DtypeOps 𝕋) (req : Json) (n : Nat) :
    Except String (List (PolyZonotope (Vec 𝕋 n))) := do
  pure (← (← arrField req "R").mapM (parsePolyZonotopeFixed dops.readExact n)).toList

/-- The settings `p` (elementary functions), `piSteps` and `rootSteps` (default 8). -/
private def aux_settings (req : Json) : Except String (Nat × Nat × Nat) := do
  let opt := fun name => if (fieldOpt req name).isSome then natField req name else pure 8
  pure (← natField req "p", ← opt "piSteps", ← opt "rootSteps")


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `location.guardInward`: `GuardRegion.inwardFloat`, per set of `R` whether no stay of positive
length leaves through the guard. -/
def handleLocationGuardInward (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "guardInward" req
    ["n", "m", "f", "U", "invariant", "guard", "R", "split", "p", "piSteps", "rootSteps"]
  let n ← natField req "n"
  let m ← if (fieldOpt req "m").isSome then natField req "m" else pure 0
  let fs ← (← arrField req "f").mapM (parseDynExpr dops n m)
  if h : fs.size = n then
    let U ← match fieldOpt req "U" with
      | some u => parseZonotopeFixed dops.readExact m u
      | none => pure (Zonotope.origin m)
    let inv ← parseGuardRegion dops "guardInward" n (← field req "invariant")
    let G ← parseGuardRegion dops "guardInward" n (← field req "guard")
    let (p, k, roots) ← aux_settings req
    let split ← if (fieldOpt req "split").isSome then natField req "split" else pure 0
    let flow : Fin n → DynExpr 𝕋 := fun i => fs[i.val]'(h ▸ i.isLt)
    pure [("inward", Json.arr ((← aux_sets dops req n).map fun S =>
      Json.bool (GuardRegion.inwardFloat p k roots split inv flow U G S)).toArray)]
  else throw s!"`f` has {fs.size} components, expected n = {n}"

/-- `location.guardCut`: `GuardRegion.cutFloat` for a level-set guard, the part of the sets `R` in
it; `Z` is `null` where no state of them is. -/
def handleLocationGuardCut (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "guardCut" req ["n", "guard", "R", "tol", "p", "piSteps", "rootSteps"]
  let n ← natField req "n"
  let G ← parseGuardRegion dops "guardCut" n (← field req "guard")
  if let .polytope _ := G then
    throw "guardCut: a polytope guard is cut by `location.guardIntersect_*`"
  let (p, k, roots) ← aux_settings req
  let tol ← if (fieldOpt req "tol").isSome then
      dops.readExact "tol" (← scalarField req "tol") else pure FloatOps.zero
  match ← aux_sets dops req n with
  | [] => throw "guardCut: `R` needs a set"
  | R₀ :: Rs =>
    -- the method and the bases are read for a polytope only
    match G.cutFloat p k roots tol (hashedColumnOrder #[]) .zonoGirard (fun _ _ => []) R₀ Rs with
    | some (some S) => pure [("Z", printPolyZonotope dops.showExact S)]
    | _ => pure [("Z", Json.null)]

/-- `location.guardIntersect_levelSet`: `Location.guardIntersectLevelSetFloat` of the zonotopes
`R` of a crossing with the guard `f = 0`. -/
def handleGuardIntersectLevelSet (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "guardIntersect_levelSet" req ["n", "f", "R", "tol", "p", "k", "steps"]
  let n ← natField req "n"
  let f ← parseDynExpr dops n 0 (← field req "f")
  let Rs ← (← arrField req "R").toList.mapM (parseZonotopeFixed dops.readExact n)
  let tol ← dops.readExact "tol" (← scalarField req "tol")
  let p ← if (fieldOpt req "p").isSome then natField req "p" else pure 20
  let k ← if (fieldOpt req "k").isSome then natField req "k" else pure 8
  let steps ← if (fieldOpt req "steps").isSome then natField req "steps" else pure 60
  match Rs with
  | [] => throw "guardIntersect_levelSet: `R` needs a set"
  | Z₀ :: Zs =>
    match Location.guardIntersectLevelSetFloat p k steps f tol (hashedColumnOrder #[]) Z₀ Zs with
    | none => pure [("empty", Json.bool true), ("box", Json.bool false)]
    | some (.inl B) => pure [("empty", Json.bool false), ("box", Json.bool true),
        ("lo", printVec dops.showExact B.inf), ("hi", printVec dops.showExact B.sup)]
    | some (.inr P) => pure [("empty", Json.bool false), ("box", Json.bool false),
        ("Z", printPolyZonotope dops.showExact P)]

/-- `location.guardMiss`: `GuardRegion.missFloat`, per set of `R` whether it is proved clear of the
region. -/
def handleLocationGuardMiss (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "guardMiss" req ["n", "guard", "R", "split", "p", "piSteps", "rootSteps"]
  let n ← natField req "n"
  let G ← parseGuardRegion dops "guardMiss" n (← field req "guard")
  let (p, k, roots) ← aux_settings req
  let split ← if (fieldOpt req "split").isSome then natField req "split" else pure 0
  pure [("miss", Json.arr ((← aux_sets dops req n).map fun S =>
    Json.bool (G.missFloat p k roots split S)).toArray)]

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
