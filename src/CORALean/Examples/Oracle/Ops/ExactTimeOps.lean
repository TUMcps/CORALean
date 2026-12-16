import CORALean.Global.Float.RatUp
import CORALean.Examples.Oracle.Ops.OpCommon

/-!
# `global.exactTime`: CORA.cpp's exact time

CORA.cpp's `ExactTime` keeps a sum of doubles as an integer count of `2^-1074`: in Lean a
rational. The op sums the lists `a` and `b` and replies with `sum`, `diff` (`Σa - Σb`), `times`
(`k Σa`) as `"N*2^-1074"`, `lt`, `le`, `nearest` and `diffNearest` (to nearest, ties to even),
`ratUp` and `diffRatUp` (`ratUp`, `0` below `0`). At `nearest` only: `ratUp` is no enclosure.

## Inputs
* `dops` – dtype operations
* `req` – request: `a`, `b` (lists of scalars, `b` optional), `k` (optional)

## Output
* the response fields, or an error message
-/

-- Authors:       Claude Sonnet 5.5
-- Written:       16-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float FloatOps
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The time of a scalar of the wire, a double: `m * 2^e`. -/
private def aux_rat (x : ExactScalar) : Except String ℚ :=
  match x with
  | .dy ⟨m, e⟩ => pure (if e ≥ 0 then (m * 2 ^ e.toNat : ℤ) else (m : ℚ) / (2 ^ (-e).toNat : ℕ))
  | .decNeg _ _ => throw "exactTime: a time is a sum of doubles, not a decimal fraction"

/-- The sum of the list `name`, `0` if it is missing. -/
private def aux_sum (req : Json) (name : String) : Except String ℚ :=
  match fieldOpt req name with
  | none | some Json.null => pure 0
  | some (Json.arr a) => a.foldlM (init := (0 : ℚ)) fun s j => do
    pure (s + (← aux_rat (← scalarField (Json.mkObj [(name, j)]) name)))
  | some _ => throw s!"exactTime: field `{name}` must be a list of scalars"

/-- An exact count of `2^-1074`, as `ExactTime::text` prints it. -/
private def aux_text (q : ℚ) : String := s!"{(q * 2 ^ 1074).num}*2^-1074"

/-- The exponent `e` of `2^e ≤ |q| < 2^(e+1)`, for `q ≠ 0`. -/
private def aux_exponent (q : ℚ) : ℤ :=
  let k : ℤ := (Nat.log2 q.num.natAbs : ℤ) - (Nat.log2 q.den : ℤ)
  if (2 : ℚ) ^ k ≤ |q| then k else k - 1

/-- The nearest double to the time, ties to even: the 53 bits from the leading one (fewer
below `2^-1022`, down to `2^-1074`), rounded, as the exact scalar `m * 2^e` that the wire reads. -/
private def aux_nearest (q : ℚ) : String :=
  if q = 0 then showExactDyadic ⟨0, 0⟩ else
    -- the unit in the last place, and the count of units
    let ulp : ℤ := max (aux_exponent q - 52) (-1074)
    let units : ℚ := |q| / (2 : ℚ) ^ ulp
    let floor : ℤ := ⌊units⌋
    let frac : ℚ := units - floor
    -- ties to even
    let rounded : ℤ :=
      if frac < 1 / 2 then floor else if 1 / 2 < frac then floor + 1
      else if floor % 2 = 0 then floor else floor + 1
    showExactDyadic ⟨if q < 0 then -rounded else rounded, ulp⟩


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `global.exactTime`: the sums, differences, multiples and comparisons of exact times and their
roundings to a scalar. -/
def handleExactTime (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "exactTime" req ["a", "b", "k"]
  if dops.guaranteed then
    throw s!"exactTime: not served at the guaranteed dtype `{dops.label}`: `ratUp` is no \
      enclosure; use dtype `nearest`"
  -- the times: Σa, Σb, their difference and k times Σa
  let a ← aux_sum req "a"
  let b ← aux_sum req "b"
  let k ← match fieldOpt req "k" with
    | none => pure 0
    | some _ => natField req "k"
  let d := a - b
  pure [("sum", Json.str (aux_text a)), ("diff", Json.str (aux_text d)),
    ("times", Json.str (aux_text (k * a))), ("lt", Json.bool (decide (a < b))),
    ("le", Json.bool (decide (a ≤ b))), ("nearest", Json.str (aux_nearest a)),
    ("diffNearest", Json.str (aux_nearest d)),
    ("ratUp", Json.str (dops.showExact (ratUp (𝕋 := 𝕋) a))),
    ("diffRatUp", Json.str (dops.showExact (ratUp (𝕋 := 𝕋) d)))]

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
