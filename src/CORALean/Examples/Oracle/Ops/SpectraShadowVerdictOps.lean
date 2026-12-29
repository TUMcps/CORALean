import CORALean.ContSet.SpectraShadow.Float.Operations.BoundedCertified
import CORALean.ContSet.SpectraShadow.Float.Operations.ContainsCertified
import CORALean.ContSet.SpectraShadow.Float.Operations.InteriorCertified
import CORALean.ContSet.SpectraShadow.Float.Operations.PointCertified
import CORALean.ContSet.SpectraShadow.Float.Operations.PointsCertified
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
-- Last update:   29-December-2026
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

/-- A fraction `"-1f/20"`, both parts in hexadecimal. -/
private def aux_fraction (s : String) : Except String ℚ := do
  let digits := fun t : String => t.toList.foldlM (init := 0) fun v c =>
    if c.isDigit then pure (16 * v + (c.toNat - '0'.toNat))
    else if 'a' ≤ c ∧ c ≤ 'f' then pure (16 * v + (c.toNat - 'a'.toNat + 10))
    else throw s!"`{s}` is not a fraction in hexadecimal"
  let negative := s.startsWith "-"
  match (if negative then (s.drop 1).toString else s).splitOn "/" with
  | [p, q] =>
    let v : ℚ := mkRat (← digits p : ℕ) (← digits q)
    pure (if negative then -v else v)
  | _ => throw s!"`{s}` is not a fraction in hexadecimal"

/-- A dual matrix of the wire, row by row; none for `null`. -/
private def aux_dual (j : Json) : Except String (Option (Array (Array ℚ))) :=
  match j with
  | .null => pure none
  | j => do
    pure (some (← (← j.getArr?).mapM fun row => do
      (← row.getArr?).mapM fun v => do aux_fraction (← v.getStr?)))

/-- The variables of points in the field `hints`, `m` each. -/
private def aux_hints (dops : DtypeOps 𝕋) (req : Json) (m : ℕ) :
    Except String (List (Array 𝕋)) := do
  if !finiteFields req ["hints"] then throw "`hints`: a certificate needs finite values"
  pure (← readFloatRows dops req "hints" m).toList

/-- The dual matrices in the field `duals`, `none` beyond them. -/
private def aux_duals (req : Json) : Except String (ℕ → Option (Array (Array ℚ))) := do
  let all ← match fieldOpt req "duals" with
    | some j => (← j.getArr?).mapM aux_dual
    | none => pure #[]
  pure fun i => all.getD i none

/-- The support function along `d`: whether the shadow is proved empty, and the bound. -/
private def aux_support {n : ℕ} (S : SpectraShadow 𝕋 (Vec 𝕋 n)) (H : HalfspaceRows 𝕋)
    (Y : Option (Array (Array ℚ))) (d : Vec 𝕋 n) : Except String (Bool × Option 𝕋) := do
  let q ← S.supportCertified H Y d
  pure (q.empty, q.lower.map neg)

/-- `spectraShadow.supportFunc`, with one dual matrix or by the rows: `value` along `d`, `null`
where none is proved, and `empty`. -/
private def aux_supportFunc (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "supportFunc" req ["S", "H", "duals", "d"]
  let s ← parseSpectraShadow dops req "S"
  let (empty, v) ← aux_support s.S (← readFiniteRows dops req "H") ((← aux_duals req) 0)
    (← aux_vector dops req "d" s.n)
  pure [("value", showCertified dops v), ("empty", Json.bool empty)]

/-- `spectraShadow.interval`, the dual matrix of the axis `i` upward at `2i`, downward at `2i + 1`:
the bounds along the axes, `null` where none is proved. -/
private def aux_interval (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "interval" req ["S", "H", "duals"]
  let s ← parseSpectraShadow dops req "S"
  let H ← readFiniteRows dops req "H"
  let Y ← aux_duals req
  let up ← (List.finRange s.n).mapM fun i : Fin s.n =>
    aux_support s.S H (Y (2 * i)) (Pi.single i one)
  let lo ← (List.finRange s.n).mapM fun i : Fin s.n =>
    aux_support s.S H (Y (2 * i + 1)) (Pi.single i (neg one))
  pure [("empty", Json.bool ((up ++ lo).any (·.1))),
    ("inf", Json.arr (lo.map fun v => showCertified dops (v.2.map neg)).toArray),
    ("sup", Json.arr (up.map fun v => showCertified dops v.2).toArray)]

/-- `spectraShadow.representsa` of `emptySet`, `point` or `origin`, the last two with the variables
`hints` of a point and the point `p`. -/
private def aux_representsa (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "representsa" req ["S", "H", "duals", "type", "hints", "p", "tol"]
  let s ← parseSpectraShadow dops req "S"
  let H ← readFiniteRows dops req "H"
  match ← strField req "type" with
  | "emptySet" => valueBool (← aux_support s.S H ((← aux_duals req) 0) fun _ => zero).1
  | "point" | "origin" =>
    valueBool (s.S.pointCertified H (← aux_duals req) (← aux_hints dops req s.S.m)
      (← aux_vector dops req "p" s.n)
      (← readFloatScalar dops "tol" (← field req "tol")))
  | t => throw s!"representsa: `type` must be emptySet, point or origin, not `{t}`"

/-- `spectraShadow.contains`: whether the variables `hints` prove `p` at most `reach` from `S`. -/
private def aux_contains (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "contains" req ["S", "H", "hints", "p", "reach"]
  let s ← parseSpectraShadow dops req "S"
  valueBool (s.S.containsCertified (← readFiniteRows dops req "H") (← aux_hints dops req s.S.m)
    (← aux_vector dops req "p" s.n) (← readFloatScalar dops "reach" (← field req "reach")))

/-- `spectraShadow.polytope`: for `outer` the bounds along the rows of `d`, a dual matrix each,
`null` where none is proved; for `inner` whether the variables `hints`, a list per point, prove the
rows of `points` at most their `reach` from the shadow. -/
private def aux_polytope (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "polytope" req ["S", "H", "type", "duals", "d", "points", "hints", "reach"]
  let s ← parseSpectraShadow dops req "S"
  let H ← readFiniteRows dops req "H"
  -- the field `name` of row `i`, as a request of its own
  let row := fun (name : String) (i : ℕ) => do
    match (← (← field req name).getArr?)[i]? with
    | some j => pure (Json.mkObj [(name, j)])
    | none => throw s!"`{name}` has no entry {i}"
  let count := fun (name : String) => do pure (← (← field req name).getArr?).size
  match ← strField req "type" with
  | "outer" =>
    let Y ← aux_duals req
    let values ← (List.range (← count "d")).mapM fun i => do
      pure (← aux_support s.S H (Y i) (← aux_vector dops (← row "d" i) "d" s.n)).2
    pure [("value", Json.arr (values.map (showCertified dops)).toArray)]
  | "inner" =>
    let reach ← aux_finite dops req "reach"
    let kept ← (List.range (← count "points")).mapM fun i => do
      pure (s.S.containsCertified H (← aux_hints dops (← row "hints" i) s.S.m)
        (← aux_vector dops (← row "points" i) "points" s.n) (reach.getD i zero))
    pure [("value", Json.arr (kept.map Json.bool).toArray)]
  | t => throw s!"polytope: `type` must be inner or outer, not `{t}`"

/-- `spectraShadow.zonotope`: the center and the generators one after the other, those that are
zero dropped; `null` without a proof that the variables are bounded. -/
private def aux_zonotope (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "zonotope" req ["S", "H", "duals"]
  let s ← parseSpectraShadow dops req "S"
  match s.S.zonotopeCertified (← readFiniteRows dops req "H") (← aux_duals req) with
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
  ["contains", "interval", "isBounded", "isFullDim", "polytope", "provedPoints", "representsa",
    "supportFunc", "zonotope"]

/-- `op` of `spectraShadow.`, run; `none` for a name this file does not serve. -/
@[noinline, nospecialize]
def handleSpectraShadowVerdictOp (dops : DtypeOps 𝕋) (op : String) (req : Json) : Option Resp :=
  match op with
  | "contains" => some (aux_contains dops req)
  | "interval" => some (aux_interval dops req)
  | "isBounded" => some (do
    checkFields op req ["S", "H", "duals"]
    let s ← parseSpectraShadow dops req "S"
    valueBool (s.S.boundedCertified (← readFiniteRows dops req "H") (← aux_duals req)))
  | "isFullDim" => some (do
    checkFields op req ["S", "H", "hint", "tol"]
    let s ← parseSpectraShadow dops req "S"
    valueBool (s.S.interiorCertified (← readFiniteRows dops req "H")
      (← aux_finite dops req "hint") (← readFloatScalar dops "tol" (← field req "tol"))))
  | "polytope" => some (aux_polytope dops req)
  -- the points, if the variables `hints`, a list per point, prove each at most `reach` from `S`
  | "provedPoints" => some (do
    checkFields op req ["S", "H", "points", "hints", "reach"]
    let s ← parseSpectraShadow dops req "S"
    let hints ← (← arrField req "hints").mapM fun h =>
      aux_hints dops (Json.mkObj [("hints", h)]) s.S.m
    showVecPoints dops (s.S.pointsCertified (← readFiniteRows dops req "H") hints
      (← readVecPoints dops req "points" s.n)
      (← readFloatScalar dops "reach" (← field req "reach"))))
  | "representsa" => some (aux_representsa dops req)
  | "supportFunc" => some (aux_supportFunc dops req)
  | "zonotope" => some (aux_zonotope dops req)
  | _ => none

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
