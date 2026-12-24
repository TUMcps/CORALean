import CORALean.Global.LinProg.Certify.Operations.Certify
import CORALean.Global.LinProg.Certify.Operations.CertifyAffine
import CORALean.Global.LinProg.Certify.Operations.OfHalfspaces
import CORALean.Global.LinProg.FactorPrograms
import CORALean.ContSet.ConZonotope.Float.Operations.CutFloat
import CORALean.Examples.Oracle.Ops.WireScalars

/-!
# `conZonotope.factorPrograms`: CORA.cpp's linear programs of a constrained zonotope

`priv_linear_programs.cpp` of `ConZonotope` on the factor polytope in the unit box, at `nearest`
only. `Z = {"n", "m", "c", "G", "A", "b"}` has `n` rows of `m` generators and the constraint rows
on the factors, the request `directions`. The reply is `isEmpty`, `factorRanges` (`lower`,
`upper`), and per direction the `range` and the `support` (`value`, `point`), `null` if no factors
exist. With `certify` true the answers are checked (`certify_sound`, `certifyAffine_sound`), `null`
where unproved, the support a `value` above `dᵀ(c + G x)` and exactly feasible factors `x`.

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


/-- CORA.cpp's factor program: `A x = b` with the factors between `-1` and `1`, no cost. -/
private def aux_factorProgram (Z : HostConZonotope 𝕋) : LinProg 𝕋 :=
  { LinProg.ofHalfspaces { n := Z.m, A := #[], b := #[], Ae := Z.A, be := Z.b } #[] #[] with
    lb := Array.replicate Z.m (neg one), ub := Array.replicate Z.m one }

/-- A certificate that claims nothing. -/
private def aux_noClaim : LinProgCertificate 𝕋 := ⟨none, none, none, false⟩

/-- The checked range and support of `dᵀ(c + G x)`: the range from the programs of `d` and `-d`,
the support from that of `-d` alone, `null` for factors proved not to exist. -/
private def aux_directionCertified (dops : DtypeOps 𝕋) (Z : HostConZonotope 𝕋) (d : Array 𝕋) :
    Except String Json := do
  let lp := aux_factorProgram Z
  -- the lower end of `d` and, negated, of `-d`
  let both ← lp.certifyAffine Z.G Z.c [d, d.map neg]
  let low := (both.getD 0 (#[], aux_noClaim)).2
  let high := (both.getD 1 (#[], aux_noClaim)).2
  let range := if low.empty then Json.null else
    Json.arr #[showCertified dops low.lower, showCertified dops (high.lower.map neg)]
  -- the maximum is the negated minimum of `-d`, at the factors that hold exactly
  let best := ((← lp.certifyAffine Z.G Z.c [d.map neg]).getD 0 (#[], aux_noClaim)).2
  let support := if best.empty then Json.null else Json.mkObj
    [("value", showCertified dops (best.lower.map neg)),
     ("x", aux_option (showFloatScalars dops) best.point)]
  pure (Json.mkObj [("range", range), ("support", support)])

/-- `conZonotope.factorPrograms` checked: emptiness, the factor ranges and the directions. -/
private def aux_programsCertified (dops : DtypeOps 𝕋) (Z : HostConZonotope 𝕋)
    (directions : Array (Array 𝕋)) (finite : Bool) : Resp := do
  if Z.m = 0 then throw "factorPrograms: checked, the set needs a factor"
  if !finite then
    let nulls := Json.arr (Array.replicate Z.m Json.null)
    let per := Json.mkObj [("range", Json.null), ("support", Json.null)]
    return [("isEmpty", Json.null), ("directions", Json.arr (directions.map fun _ => per)),
      ("factorRanges", Json.mkObj [("lower", nulls), ("upper", nulls)])]
  let lp := aux_factorProgram Z
  -- emptiness from the program of the cost zero: proved, refuted by a point, or neither
  let zeroQ ← lp.certify [Array.replicate Z.m zero]
  let isEmpty := if zeroQ.any (·.2.empty) then Json.bool true
    else if zeroQ.any (·.2.point.isSome) then Json.bool false else Json.null
  -- the box of the factors from the unit costs `e_j`, `-e_j`
  let units := (List.range Z.m).flatMap fun j =>
    let e := (Array.replicate Z.m zero).set! j one
    [e, (Array.replicate Z.m zero).set! j (neg one)]
  let qs ← lp.certify units
  let side (k : ℕ) := (qs.getD k (#[], aux_noClaim)).2.lower
  let box := Json.mkObj
    [("lower", Json.arr ((List.range Z.m).map fun j =>
       showCertified dops (side (2 * j))).toArray),
     ("upper", Json.arr ((List.range Z.m).map fun j =>
       showCertified dops ((side (2 * j + 1)).map neg)).toArray)]
  let per ← directions.mapM (aux_directionCertified dops Z)
  pure [("isEmpty", isEmpty), ("directions", Json.arr per), ("factorRanges", box)]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `conZonotope.factorPrograms`. -/
def handleConZonotopePrograms (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "factorPrograms" req ["Z", "directions", "certify"]
  dops.requireNearestSolver "factorPrograms"
  let Z ← aux_zonotope dops req
  -- per direction the range of dᵀ(c + G x) and its support
  let directions ← readFloatRows dops req "directions" Z.n
  if ← certifyField req then
    let finite := finiteFields (← field req "Z") ["c", "G", "A", "b"] &&
      finiteFields req ["directions"]
    return ← aux_programsCertified dops Z directions finite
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
@[noinline, nospecialize]
def handleConZonotopeProgramOp (dops : DtypeOps 𝕋) (op : String) (req : Json) : Option Resp :=
  match op with
  | "factorPrograms" => some (handleConZonotopePrograms dops req)
  | "cut" => some (handleConZonotopeCut dops req)
  | _ => none

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
