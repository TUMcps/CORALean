import CORALean.Global.Float.SoundFloatArithmetic
import CORALean.Examples.Oracle.Ops.OpCommon
import CORALean.Examples.Oracle.Codec

/-!
# The rounding margins of CORA.cpp's lines

The constants that CORA.cpp's lines of the activations take: powers of two, multiples of binary64's
`eps`, and the least width that a chord divides by.

## Inputs
* `k` – the exponent

## Output
* the margins of the lines
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `2⁻ᵏ`, exact: CORA.cpp's `N eps` of binary64 for `N = 2⁵²⁻ᵏ` (`64 eps` the cube's margin,
`32 eps` the inverse's, `eps` and `4 eps` the trigonometric lines'). -/
def halvings (k : ℕ) : 𝕋 := FloatOps.half^[k] FloatOps.one

/-- CORA.cpp's rounding margin of the exponential's and the reciprocal's bands, `16 eps` of
binary64, `2⁻⁴⁸` (exact). -/
def bandMargin : 𝕋 := halvings 48

/-- CORA.cpp's `kTiny`, `1e-300` in binary64, the least width its exponential's chord divides by:
the request's `tiny`, or that one (exact only at binary64); the lines' theorems need it positive. -/
def tinyOf (dops : DtypeOps 𝕋) (req : Json) : Except String 𝕋 := do
  let tj := (fieldOpt req "tiny").getD (Json.str "6032057205060441*2^-1049")
  let τ ← dops.readExact "tiny" (← scalarField (Json.mkObj [("tiny", tj)]) "tiny")
  if ToRat.toRat τ ≤ 0 then throw "`tiny` must be positive"
  pure τ

/-- `N * 2⁻⁵²`, CORA.cpp's `N eps` of binary64 (exact for `N < 2⁵³`). -/
def epsTimes (dops : DtypeOps 𝕋) (N : ℕ) : Except String 𝕋 := do
  dops.readExact "eps" (← scalarField (Json.mkObj [("eps", Json.str s!"{N}*2^-52")]) "eps")

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
