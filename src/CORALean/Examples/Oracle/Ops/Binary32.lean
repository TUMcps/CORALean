import CORALean.NN.Definitions.SetBasedNetRound32
import CORALean.Examples.Oracle.Ops.OpCommon
import CORALean.Examples.Oracle.Codec

/-!
# The roundings to binary32 of the verification's ops

CORA.cpp's verification casts doubles to `float`. The dtypes of the oracle do it through the exact
value of a scalar (`toBinary32`); `roundings32` are the three that `SetBasedNet.verify` and the ops
beside it take, a value beyond binary32's range kept as it is.

## Inputs
* `dops` – dtype operations
* `mode` – `nearest` (ties to even), `up` or `down`
* `x` – scalar

## Output
* the rounded scalar, or an error message
-/

-- Authors:       Claude Opus 5.5, Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `x` rounded to binary32 by `mode`, through its exact value. -/
def toBinary32 (dops : DtypeOps 𝕋) (mode : String) (x : 𝕋) : Except String 𝕋 := do
  let d ← scalarField (Lean.Json.mkObj [("x", Lean.Json.str (dops.showExact x))]) "x"
  let (v, _, _) ← ieeeRoundToScalar IEEEFormat.binary32 mode d
  dops.readExact "x" (.dy ⟨v.mantissa, v.exponent⟩)

/-- The roundings to binary32. -/
def roundings32 (dops : DtypeOps 𝕋) : SetBasedNet.Round32 𝕋 where
  near x := (toBinary32 dops "nearest" x).toOption.getD x
  up x := (toBinary32 dops "up" x).toOption.getD x
  down x := (toBinary32 dops "down" x).toOption.getD x

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
