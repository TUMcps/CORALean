import CORALean.ContSet.SpectraShadow.Float.Operations.BoundedCertified
import CORALean.ContSet.SpectraShadow.Float.Operations.ContainsCertified
import CORALean.ContSet.SpectraShadow.Float.Operations.InteriorCertified
import CORALean.ContSet.SpectraShadow.Float.Operations.PointCertified
import CORALean.ContSet.SpectraShadow.Float.Operations.SupportCertified
import CORALean.ContSet.SpectraShadow.Float.Operations.ZonotopeCertified
import CORALean.Examples.Oracle.Ops.SpectraShadowOps
import CORALean.Examples.Oracle.Ops.WireScalars

/-!
# Oracle ops: the programs of a spectrahedral shadow, certified

`supportFunc`, `interval`, `isBounded`, `representsa`, `contains`, `isFullDim` and `zonotope` of
`spectraShadow.`. Beside the shadow `S` a request hands over `H`, the linear rows into which
CORA.cpp splits the matrix inequality; what is not checked against the inequality is only a hint.

## Inputs
* none

## Output
* the names of the ops, which `handleSpectraShadowVerdictOp` serves
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float FloatOps
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A list of finite scalars in field `name`. -/
private def aux_finite (dops : DtypeOps 𝕋) (req : Json) (name : String) :
    Except String (Array 𝕋) := do
  if !finiteFields req [name] then throw s!"`{name}`: a certificate needs finite values"
  readFloatScalars dops req name

/-- Such a list as a vector of `n` entries. -/
private def aux_vector (dops : DtypeOps 𝕋) (req : Json) (name : String) (n : ℕ) :
    Except String (Vec 𝕋 n) := do
  let v ← aux_finite dops req name
  if v.size ≠ n then throw s!"`{name}` has {v.size} entries, expected {n}"
  pure fun i => v.getD i zero

/-- The support function along `d`: whether the shadow is proved empty, and the bound. -/
private def aux_support {n : ℕ} (S : SpectraShadow 𝕋 (Vec 𝕋 n)) (H : HalfspaceRows 𝕋)
    (d : Vec 𝕋 n) : Except String (Bool × Option 𝕋) := do
  let q ← S.supportCertified H d
  pure (q.empty, q.lower.map neg)

/-- `spectraShadow.supportFunc`: `value` along `d`, `null` where none is proved, and `empty`. -/
private def aux_supportFunc (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "supportFunc" req ["S", "H", "d"]
  let s ← parseSpectraShadow dops req "S"
  let (empty, v) ← aux_support s.S (← readFiniteRows dops req "H") (← aux_vector dops req "d" s.n)
  pure [("value", showCertified dops v), ("empty", Json.bool empty)]

/-- `spectraShadow.interval`: the bounds along the axes, `null` where none is proved. -/
private def aux_interval (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "interval" req ["S", "H"]
  let s ← parseSpectraShadow dops req "S"
  let H ← readFiniteRows dops req "H"
  let up ← (List.finRange s.n).mapM fun i => aux_support s.S H (Pi.single i one)
  let lo ← (List.finRange s.n).mapM fun i => aux_support s.S H (Pi.single i (neg one))
  pure [("empty", Json.bool ((up ++ lo).any (·.1))),
    ("inf", Json.arr (lo.map fun v => showCertified dops (v.2.map neg)).toArray),
    ("sup", Json.arr (up.map fun v => showCertified dops v.2).toArray)]

/-- `spectraShadow.representsa` of `emptySet`, `point` or `origin`, the last two with the variables
`hint` of a point and the point `p`. -/
private def aux_representsa (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "representsa" req ["S", "H", "type", "hint", "p", "tol"]
  let s ← parseSpectraShadow dops req "S"
  let H ← readFiniteRows dops req "H"
  match ← strField req "type" with
  | "emptySet" => valueBool (← aux_support s.S H fun _ => zero).1
  | "point" | "origin" =>
    valueBool (s.S.pointCertified H (← aux_finite dops req "hint") (← aux_vector dops req "p" s.n)
      (← readFloatScalar dops "tol" (← field req "tol")))
  | t => throw s!"representsa: `type` must be emptySet, point or origin, not `{t}`"

/-- `spectraShadow.contains`: whether the variables `hints` prove `p` at most `reach` from `S`. -/
private def aux_contains (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "contains" req ["S", "H", "hints", "p", "reach"]
  let s ← parseSpectraShadow dops req "S"
  if !finiteFields req ["hints"] then throw "`hints`: a certificate needs finite values"
  let hints ← readFloatRows dops req "hints" s.S.m
  valueBool (s.S.containsCertified (← readFiniteRows dops req "H") hints.toList
    (← aux_vector dops req "p" s.n) (← readFloatScalar dops "reach" (← field req "reach")))

/-- `spectraShadow.zonotope`: the center and the generators one after the other, those that are
zero dropped; `null` without a proof that the variables are bounded. -/
private def aux_zonotope (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "zonotope" req ["S", "H"]
  let s ← parseSpectraShadow dops req "S"
  match s.S.zonotopeCertified (← readFiniteRows dops req "H") with
  | none => pure [("Z", Json.null)]
  | some Z =>
    -- the columns, one per generator
    let G := (List.range Z.m).toArray.map fun j => Z.G.map fun row => row.getD j zero
    let G := G.filter fun g => g.any fun a => (ToRat.toRat a ≠ 0 : Bool)
    pure [("Z", Json.mkObj [("c", showFloatScalars dops Z.c),
      ("G", showFloatScalars dops (G.foldl (· ++ ·) #[]))])]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The ops of this file, their names without the class prefix. -/
def spectraShadowVerdictOpNames : List String :=
  ["contains", "interval", "isBounded", "isFullDim", "representsa", "supportFunc", "zonotope"]

/-- `op` of `spectraShadow.`, run; `none` for a name this file does not serve. -/
@[noinline, nospecialize]
def handleSpectraShadowVerdictOp (dops : DtypeOps 𝕋) (op : String) (req : Json) : Option Resp :=
  match op with
  | "contains" => some (aux_contains dops req)
  | "interval" => some (aux_interval dops req)
  | "isBounded" => some (do
    checkFields op req ["S", "H"]
    let s ← parseSpectraShadow dops req "S"
    valueBool (s.S.boundedCertified (← readFiniteRows dops req "H")))
  | "isFullDim" => some (do
    checkFields op req ["S", "H", "hint", "tol"]
    let s ← parseSpectraShadow dops req "S"
    valueBool (s.S.interiorCertified (← readFiniteRows dops req "H")
      (← aux_finite dops req "hint") (← readFloatScalar dops "tol" (← field req "tol"))))
  | "representsa" => some (aux_representsa dops req)
  | "supportFunc" => some (aux_supportFunc dops req)
  | "zonotope" => some (aux_zonotope dops req)
  | _ => none

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
