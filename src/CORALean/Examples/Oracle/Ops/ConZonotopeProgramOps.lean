import CORALean.Global.LinProg.Certify.Operations.HeldCertified
import CORALean.Global.LinProg.Certify.Operations.Certify
import CORALean.Global.LinProg.Certify.Operations.CertifyAffine
import CORALean.Global.LinProg.Certify.Operations.HostContainsCertified
import CORALean.Global.LinProg.Certify.Operations.HostIsFullDimCertified
import CORALean.Global.LinProg.Certify.Operations.OfHalfspaces
import CORALean.Global.LinProg.FactorPrograms
import CORALean.ContSet.ConZonotope.Float.Operations.CutFloat
import CORALean.Examples.Oracle.Ops.SetCodec
import CORALean.Examples.Oracle.Ops.WireScalars
import CORALean.Global.LinProg.Certify.Operations.PointsCertified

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
  let Z ← readHostConZonotope dops (← field req "Z")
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
  let Z ← readHostConZonotope dops (← field req "Z")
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

/-- `conZonotope.containsExact`: whether the point `p` is proved in `Z`, up to `tol`
(`HostConZonotope.containsCertified`). -/
def handleConZonotopeContainsExact (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "containsExact" req ["Z", "p", "tol"]
  let Z ← readHostConZonotope dops (← field req "Z")
  let p ← readFloatScalars dops req "p"
  if p.size ≠ Z.n then throw s!"containsExact: `p` has {p.size} entries, expected {Z.n}"
  valueBool (Z.containsCertified (← readFloatScalar dops "tol" (← field req "tol")) p)

/-- `conZonotope.isFullDimExact`: whether `Z` is proved to have an interior point
(`HostConZonotope.isFullDimCertified`). -/
def handleConZonotopeIsFullDimExact (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "isFullDimExact" req ["Z", "tol"]
  let Z ← readHostConZonotope dops (← field req "Z")
  let tol ← readFloatScalar dops "tol" (← field req "tol")
  valueBool (HostConZonotope.isFullDimCertified tol Z.exact Z)

/-- `conZonotope.heldCertified`: whether `T` is proved to hold `S`, or the `members` of a bundle,
moved by `shift`, up to `reach` (`ExactConZonotope.heldCertified_near`). -/
def handleConZonotopeHeld (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "heldCertified" req ["S", "members", "shift", "T", "reach", "beta", "gamma", "M", "N",
    "P", "Q"]
  let T := (← readHostConZonotope dops (← field req "T")).exact
  let S₀ ← match fieldOpt req "S" with
    | some j => HostConZonotope.exact <$> readHostConZonotope dops j
    | none => do
      let Zs ← (← arrField req "members").mapM (readHostConZonotope dops)
      if Zs.any fun Z => Z.n ≠ T.n || !Z.b.isEmpty then
        throw "heldCertified: the members are zonotopes of the dimension of `T`"
      pure (HostConZonotope.exactBundle T.n Zs)
  if S₀.n ≠ T.n then throw s!"heldCertified: `S` has {S₀.n} dimensions, `T` {T.n}"
  -- the center of the set that is held
  let shift := (← readFloatScalars dops req "shift").map ToRat.toRat
  let S := { S₀ with c := (List.range T.n).toArray.map fun i => S₀.c.getD i 0 + shift.getD i 0 }
  -- the tolerance; the hints: the map and the weights of the constraints of `S`
  let rows := fun name k => do
    pure ((← readFloatRows dops req name k).map (·.map (ToRat.toRat (𝕋 := 𝕋))))
  let reach := ToRat.toRat (← readFloatScalar dops "reach" (← field req "reach"))
  let beta := (← readFloatScalars dops req "beta").map (ToRat.toRat (𝕋 := 𝕋))
  valueBool (S.heldCertified T (Array.replicate T.n reach) beta (← rows "gamma" T.m)
    (← rows "M" S.b.size) (← rows "N" S.b.size) (← rows "P" S.b.size) (← rows "Q" S.b.size))

/-- `conZonotope.provedPoints`: the points, if the solver's `factors`, a row each, prove every one
of them near `Z` (`ExactConZonotope.pointsCertified`). -/
def handleConZonotopeProvedPoints (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "provedPoints" req ["Z", "points", "factors", "tol"]
  let Z ← readHostConZonotope dops (← field req "Z")
  showPoints dops (Z.exact.pointsCertified (← readFloatScalar dops "tol" (← field req "tol"))
    (← readPoints dops req Z.n) (← readFloatRows dops req "factors" Z.m))

/-- The ops of this file, without the `conZonotope.` prefix. -/
def conZonotopeProgramOpNames : List String :=
  ["factorPrograms", "cut", "containsExact", "isFullDimExact", "provedPoints",
    "heldCertified"]

/-- `op` of `conZonotope.`, run; `none` for a name this file does not serve. -/
@[noinline, nospecialize]
def handleConZonotopeProgramOp (dops : DtypeOps 𝕋) (op : String) (req : Json) : Option Resp :=
  match op with
  | "factorPrograms" => some (handleConZonotopePrograms dops req)
  | "cut" => some (handleConZonotopeCut dops req)
  | "containsExact" => some (handleConZonotopeContainsExact dops req)
  | "isFullDimExact" => some (handleConZonotopeIsFullDimExact dops req)
  | "provedPoints" => some (handleConZonotopeProvedPoints dops req)
  | "heldCertified" => some (handleConZonotopeHeld dops req)
  | _ => none

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
