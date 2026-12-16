import CORALean.Global.LinProg.FactorPrograms
import CORALean.ContSet.ConZonotope.Float.Operations.CutFloat
import CORALean.Examples.Oracle.Ops.WireScalars

/-!
# `conZonotope.factorPrograms`: CORA.cpp's linear programs of a constrained zonotope

`priv_linear_programs.cpp` of `ConZonotope` on the factor polytope in the unit box
(`Global/LinProg/FactorPrograms.lean`), at `nearest` only. The set is `Z = {"n", "m", "c", "G",
"A", "b"}` (`G` the `n` rows of `m` generators, `A` the constraint rows on the factors), the
request has `directions`. The reply is `isEmpty`, `factorRanges` (`lower`, `upper`), and per
direction the `range` and the `support` (`value`, `point`), `null` if no factors exist.

## Inputs
* `dops` – dtype operations
* `req` – request

## Output
* the response fields, or an error message
-/

-- Authors:       Claude Sonnet 5.5
-- Written:       17-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float FloatOps
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The constrained zonotope in field `Z`. -/
private def aux_zonotope (dops : DtypeOps 𝕋) (req : Json) : Except String (HostConZonotope 𝕋) := do
  let j ← field req "Z"
  let n ← natField j "n"
  let m ← natField j "m"
  let c ← readFloatScalars dops j "c"
  let G ← readFloatRows dops j "G" m
  let A ← readFloatRows dops j "A" m
  let b ← readFloatScalars dops j "b"
  if c.size ≠ n || G.size ≠ n || A.size ≠ b.size then
    throw "factorPrograms: `c` and `G` need `n` entries, `A` and `b` as many rows as offsets"
  pure { n, m, c, G, A, b }

/-- A result that is none as `null`. -/
private def aux_option {α : Type} (f : α → Json) : Option α → Json
  | none => Json.null
  | some a => f a


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `conZonotope.factorPrograms`. -/
def handleConZonotopePrograms (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "factorPrograms" req ["Z", "directions"]
  if dops.guaranteed then
    throw s!"factorPrograms: not served at the guaranteed dtype `{dops.label}`: the solver \
      branches on rounded values; use dtype `nearest`"
  let Z ← aux_zonotope dops req
  -- per direction the range of dᵀ(c + G x) and its support
  let directions ← readFloatRows dops req "directions" Z.n
  let per ← directions.mapM fun d => do
    let r ← factorRangeFloat Z d
    let s ← factorSupportFloat Z d
    pure (Json.mkObj
      [("range", aux_option (fun (lo, hi) => Json.arr #[showFloatScalar dops lo,
          showFloatScalar dops hi]) r),
       ("support", aux_option (fun (v, p) => Json.mkObj [("value", showFloatScalar dops v),
          ("point", showFloatScalars dops p)]) s)])
  let (lo, hi) ← factorRangesFloat Z
  pure [("isEmpty", Json.bool (← factorIsEmptyFloat Z)), ("directions", Json.arr per),
    ("factorRanges", Json.mkObj [("lower", showFloatScalars dops lo),
      ("upper", showFloatScalars dops hi)])]

/-- `conZonotope.cut`: the rows of a polytope onto the factors of a set. -/
def handleConZonotopeCut (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "cut" req ["Z", "P"]
  if dops.guaranteed then
    throw s!"cut: not served at the guaranteed dtype `{dops.label}`: CORA.cpp rounds to nearest; \
      use dtype `nearest`"
  let Z ← aux_zonotope dops req
  let P := ← field req "P"
  let n := Z.n
  let A ← readFloatRows dops P "A" n
  let b ← readFloatScalars dops P "b"
  let Ae ← readFloatRows dops P "Ae" n
  let be ← readFloatScalars dops P "be"
  if A.size ≠ b.size || Ae.size ≠ be.size then
    throw "cut: `A` and `b`, `Ae` and `be` need as many rows as offsets"
  let (C, d) := cutFloat Z.c Z.G Z.m A b Ae be
  pure [("C", Json.arr (C.map (showFloatScalars dops))), ("d", showFloatScalars dops d)]

/-- The ops of this file, without the `conZonotope.` prefix. -/
def conZonotopeProgramOpNames : List String := ["factorPrograms", "cut"]

/-- `op` of `conZonotope.`, run; `none` for a name this file does not serve. -/
def handleConZonotopeProgramOp (dops : DtypeOps 𝕋) (op : String) (req : Json) : Option Resp :=
  match op with
  | "factorPrograms" => some (handleConZonotopePrograms dops req)
  | "cut" => some (handleConZonotopeCut dops req)
  | _ => none

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
