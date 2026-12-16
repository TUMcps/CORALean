import CORALean.Examples.Oracle.Ops.OpCommon

/-!
# The wire form of scalars that may be NaN or infinite

`null` is NaN, `"inf"` and `"-inf"` the infinities, anything else the exact text of the dtype.
The ops that run CORA.cpp's solver (`global.linprog`, the programs over polytopes) send and read
scalars this way.

## Inputs
* `dops` – dtype operations
* `name` – the field name, for messages
* `j` – the wire value

## Output
* the scalar, the list of scalars, or the JSON of them
-/

-- Authors:       Claude Sonnet 5.5
-- Written:       16-December-2026
-- Last update:   ---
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
  if ToRat.isNaN x then Json.null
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

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
