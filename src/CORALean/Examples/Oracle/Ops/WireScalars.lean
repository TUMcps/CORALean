import CORALean.Global.LinProg.HalfspaceRows
import CORALean.Global.LinProg.HostConZonotope
import CORALean.Examples.Oracle.Ops.OpCommon

/-!
# The wire form of scalars that may be NaN or infinite

`null` is NaN, `"inf"` and `"-inf"` the infinities, anything else the exact text of the dtype.
The ops that run CORA.cpp's solver (`global.linprog`, the programs over polytopes) send and read
scalars this way. A dtype with a guarantee has no infinity (`divUp one zero` is no bound there), so
the bounds of a program are read as options at those dtypes, none for an infinite or NaN entry,
and a certified value is sent as `null` where there is none. With the field `certify` true
(`certifyField`) the ops answer from the checked answers at `nearest` too.
`DtypeOps.requireNearestSolver` refuses an op without a certificate at a guaranteed dtype.

## Inputs
* `dops` – dtype operations
* `name` – the field name, for messages
* `j` – the wire value

## Output
* the scalar, the list of scalars, or the JSON of them
-/

-- Authors:       Claude Sonnet 5.5, Claude Opus 5.5
-- Written:       16-December-2026
-- Last update:   21-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float FloatOps
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- A scalar of the wire (the programs over polytopes read theirs this way too): `null` is NaN,
`"inf"` and `"-inf"` the infinities. -/
def readFloatScalar (dops : DtypeOps 𝕋) (name : String) (j : Json) : Except String 𝕋 :=
  match j with
  | Json.null => pure (divUp zero zero)
  | Json.str "inf" => pure (divUp one zero)
  | Json.str "-inf" => pure (neg (divUp one zero))
  | _ => do dops.readExact name (← scalarField (Json.mkObj [(name, j)]) name)

/-- A scalar for the wire. -/
def showFloatScalar (dops : DtypeOps 𝕋) (x : 𝕋) : Json :=
  let inf : 𝕋 := divUp one zero
  if dops.guaranteed then Json.str (dops.showExact x)               -- no infinity to compare with
  else if ToRat.isNaN x then Json.null
  else if le inf x then Json.str "inf"
  else if le x (neg inf) then Json.str "-inf"
  else Json.str (dops.showExact x)

/-- A list of scalars for the wire. -/
def showFloatScalars (dops : DtypeOps 𝕋) (v : Array 𝕋) : Json :=
  Json.arr (v.map (showFloatScalar dops))

/-- A list of scalars, `#[]` if the field is missing or `null`. -/
def readFloatScalars (dops : DtypeOps 𝕋) (req : Json) (name : String) :
    Except String (Array 𝕋) :=
  match fieldOpt req name with
  | none | some Json.null => pure #[]
  | some (Json.arr a) => a.mapM (readFloatScalar dops name)
  | some _ => throw s!"linprog: field `{name}` must be a list of scalars"

/-- A list of rows of `n` scalars, `#[]` if the field is missing. -/
def readFloatRows (dops : DtypeOps 𝕋) (j : Json) (name : String) (n : ℕ) :
    Except String (Array (Array 𝕋)) :=
  match fieldOpt j name with
  | none | some Json.null => pure #[]
  | some (Json.arr rows) => rows.mapM fun row => do
    let v ← readFloatScalars dops (Json.mkObj [(name, row)]) name
    if v.size ≠ n then throw s!"`{name}`: a row has {v.size} entries, expected {n}"
    pure v
  | some _ => throw s!"polytope programs: field `{name}` must be a list of rows"

/-- The gate of an op that runs the solver and has no certificate: served at `nearest`, refused at a
guaranteed dtype; `check-axioms.lean` requires it, or `LinProg.certify`, of every handler that
reaches `linprogFloat`. -/
def DtypeOps.requireNearestSolver (dops : DtypeOps 𝕋) (op : String) : Except String Unit :=
  if dops.guaranteed then
    throw s!"{op}: not served at the guaranteed dtype `{dops.label}`: the solver branches on \
      rounded values; use dtype `nearest`"
  else pure ()

/-- A list of bounds, none for `"inf"`, `"-inf"` and `null`; `#[]` if the field is missing. -/
def readFloatBounds (dops : DtypeOps 𝕋) (req : Json) (name : String) :
    Except String (Array (Option 𝕋)) :=
  match fieldOpt req name with
  | none | some Json.null => pure #[]
  | some (Json.arr a) => a.mapM fun
    | Json.null | Json.str "inf" | Json.str "-inf" => pure none
    | j => some <$> readFloatScalar dops name j
  | some _ => throw s!"linprog: field `{name}` must be a list of scalars"

/-- The field `certify` of a request that runs the solver: whether its answers are to be checked
at `nearest` too (`LinProg.certify`); false when it is missing. -/
def certifyField (req : Json) : Except String Bool :=
  match fieldOpt req "certify" with
  | none | some Json.null => pure false
  | some j => match j.getBool? with
    | .ok b => pure b
    | .error _ => throw "field `certify` must be true or false"

/-- Whether a wire scalar is none of `null`, `"inf"` and `"-inf"`. -/
def isFiniteScalar : Json → Bool
  | .null => false
  | .str s => s != "inf" && s != "-inf"
  | _ => true

/-- Whether a scalar, a list of scalars or a list of rows holds finite scalars only. -/
def isFiniteWire (j : Json) : Bool :=
  let row := fun (x : Json) => match x with
    | .arr a => a.all isFiniteScalar
    | _ => isFiniteScalar x
  match j with
  | .arr a => a.all row
  | _ => isFiniteScalar j

/-- Whether every listed field of `j` that is there holds finite values only. A certificate needs
this: a NaN or an infinity is read bit for bit as another number. -/
def finiteFields (j : Json) (names : List String) : Bool :=
  names.all fun name => match fieldOpt j name with
    | none | some Json.null => true
    | some v => isFiniteWire v

/-- The candidates for a common zero in the field `hints`, each `{"a", "ind", "C"}`: the point, the
free variables and the approximate inverse, row by row. -/
def readZeroHints (dops : DtypeOps 𝕋) (req : Json) :
    Except String (List (Array ℚ × Array ℕ × Array (Array ℚ))) := do
  (← arrField req "hints").toList.mapM fun j => do
    if !finiteFields j ["a", "C"] then throw "`hints`: a certificate needs finite values"
    let a ← readFloatScalars dops j "a"
    let ind ← natArrField j "ind"
    let C ← readFloatRows dops j "C" ind.size
    pure (a.map ToRat.toRat, ind, C.map (·.map ToRat.toRat))

/-- `j` without the rows whose offset in the list `b` is `"inf"`, which bound nothing: those of `b`
and of `A`, a list of rows, or with `flat` a row-major list of that many columns. -/
def dropVacuousRows (j : Json) (A b : String) (flat : Option ℕ := none) : Json :=
  match fieldOpt j A, fieldOpt j b with
  | some (.arr rows), some (.arr offsets) =>
    let width := flat.getD 1
    if rows.size ≠ width * offsets.size then j else
    let keep := (List.range offsets.size).filter fun i => offsets.getD i .null != Json.str "inf"
    let kept := keep.flatMap fun i =>
      (List.range width).map fun k => rows.getD (i * width + k) .null
    (j.setObjVal! A (.arr kept.toArray)).setObjVal! b
      (.arr (keep.map (offsets.getD · .null)).toArray)
  | _, _ => j

/-- The polytope in field `name`, `{"n", "A", "b", "Ae", "be"}`, by its rows. -/
def readHalfspaceRows (dops : DtypeOps 𝕋) (req : Json) (name : String) :
    Except String (HalfspaceRows 𝕋) := do
  let j ← field req name
  let n ← natField j "n"
  let A ← readFloatRows dops j "A" n
  let b ← readFloatScalars dops j "b"
  let Ae ← readFloatRows dops j "Ae" n
  let be ← readFloatScalars dops j "be"
  if A.size ≠ b.size || Ae.size ≠ be.size then
    throw "polytope programs: `A` and `b`, `Ae` and `be` need as many rows as offsets"
  pure { n, A, b, Ae, be }

/-- The same for a certificate: without its rows of offset `"inf"`, the rest finite. -/
def readFiniteRows (dops : DtypeOps 𝕋) (req : Json) (name : String) :
    Except String (HalfspaceRows 𝕋) := do
  let P := dropVacuousRows (← field req name) "A" "b"
  if !finiteFields P ["A", "b", "Ae", "be"] then
    throw s!"`{name}`: a certificate needs finite rows"
  readHalfspaceRows dops (Json.mkObj [(name, P)]) name

/-- A constrained zonotope by its rows, `{"n", "m", "c", "G", "A", "b"}`; without `A` a zonotope. -/
def readHostConZonotope (dops : DtypeOps 𝕋) (j : Json) : Except String (HostConZonotope 𝕋) := do
  let n ← natField j "n"
  let m ← natField j "m"
  let c ← readFloatScalars dops j "c"
  let G ← readFloatRows dops j "G" m
  let A ← readFloatRows dops j "A" m
  let b ← readFloatScalars dops j "b"
  if c.size ≠ n || G.size ≠ n || A.size ≠ b.size then
    throw "a constrained zonotope needs `n` entries of `c` and `G`, and a row of `A` per offset"
  pure { n, m, c, G, A, b }

/-- The points of the field `points`, `n` finite values each. -/
def readPoints (dops : DtypeOps 𝕋) (req : Json) (n : ℕ) : Except String (Array (Array 𝕋)) := do
  if !finiteFields req ["points"] then throw "`points`: a proof needs finite values"
  readFloatRows dops req "points" n

/-- Such points as vectors. -/
def readVecPoints (dops : DtypeOps 𝕋) (req : Json) (name : String) (n : ℕ) :
    Except String (Array (Vec 𝕋 n)) := do
  if !finiteFields req [name] then throw s!"`{name}`: a proof needs finite values"
  pure ((← readFloatRows dops req name n).map fun v i => v.getD i zero)

/-- The points that are proved, `null` where one is not. -/
def showPoints (dops : DtypeOps 𝕋) (P : Option (Array (Array 𝕋))) : Resp :=
  pure [("P", match P with
    | some P => Json.arr (P.map (showFloatScalars dops))
    | none => Json.null)]

/-- The same of vectors. -/
def showVecPoints (dops : DtypeOps 𝕋) {n : ℕ} (P : Option (Array (Vec 𝕋 n))) : Resp :=
  showPoints dops (P.map (·.map Array.ofFn))

/-- A certified scalar for the wire, `null` if there is none. -/
def showCertified (dops : DtypeOps 𝕋) : Option 𝕋 → Json
  | some x => Json.str (dops.showExact x)
  | none => Json.null

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
