import CORALean.Examples.Oracle.Ops.SignalCodec
import CORALean.Specification.FourValued.Operations.And
import CORALean.Specification.FourValued.Operations.Not
import CORALean.Specification.FourValued.Operations.Or
import CORALean.Specification.Kleene.Operations.And
import CORALean.Specification.Kleene.Operations.Or

/-!
# The truth-value ops: CORA's kleene and fourValued

`kleene.<name>` and `fourValued.<name>` run CORALean's definition of CORA's operator on the codes
of `SignalCodec`: `and`, `or` (`a`, `b`), `not` (`a`), `fromBool` (`a`, a Boolean), and
`fourValued.fromKleene` (`a`, a Kleene code); the reply `value` is a code. There is no float in
them, so every dtype answers the same.

## Inputs
* `op` – op name, without the prefix
* `req` – request

## Output
* the op's reply
-/

-- Authors:       Claude Opus 5.5
-- Written:       15-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean
open Lean (Json)


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The reply `value` of a truth value. -/
private def aux_value {V : Type} [WireTruth V] (v : V) : Resp := pure [("value", printTruth v)]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `op` of `kleene.`, run; `none` for a name this file does not serve. -/
def handleKleeneOp (op : String) (req : Json) : Option Resp :=
  let a? : Except String Kleene := truthField req "a"
  let b? : Except String Kleene := truthField req "b"
  match op with
  | "and" => some (do checkFields op req ["a", "b"]; aux_value (Kleene.and (← a?) (← b?)))
  | "or" => some (do checkFields op req ["a", "b"]; aux_value (Kleene.or (← a?) (← b?)))
  | "not" => some (do checkFields op req ["a"]; aux_value (Kleene.not (← a?)))
  | "fromBool" => some (do
    checkFields op req ["a"]
    aux_value (Kleene.fromBool (← (truthField req "a" : Except String Bool))))
  | _ => none

/-- `op` of `fourValued.`, run; `none` for a name this file does not serve. -/
def handleFourValuedOp (op : String) (req : Json) : Option Resp :=
  let a? : Except String FourValued := truthField req "a"
  let b? : Except String FourValued := truthField req "b"
  match op with
  | "and" => some (do checkFields op req ["a", "b"]; aux_value (FourValued.and (← a?) (← b?)))
  | "or" => some (do checkFields op req ["a", "b"]; aux_value (FourValued.or (← a?) (← b?)))
  | "not" => some (do checkFields op req ["a"]; aux_value (FourValued.not (← a?)))
  | "fromBool" => some (do
    checkFields op req ["a"]
    aux_value (FourValued.fromBool (← (truthField req "a" : Except String Bool))))
  | "fromKleene" => some (do
    checkFields op req ["a"]
    aux_value (FourValued.fromKleene (← (truthField req "a" : Except String Kleene))))
  | _ => none

/-- Every op of `kleene.`, without the prefix. -/
def kleeneOpNames : List String := [ "and", "or", "not", "fromBool" ]

/-- Every op of `fourValued.`, without the prefix. -/
def fourValuedOpNames : List String := [ "and", "or", "not", "fromBool", "fromKleene" ]

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
