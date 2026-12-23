import CORALean.ContDynamics.LinearSys.Operations.VerifyTimeSetdiff
import CORALean.Global.Float.NearestDyadic
import CORALean.Global.Float.RatUp
import CORALean.Examples.Oracle.Ops.OpCommon

/-!
# `global.exactTime`: CORA.cpp's exact time

CORA.cpp's `ExactTime` keeps a sum of doubles as an integer count of `2^-1074`: in Lean a
rational, so sums, multiples and comparisons are exact. The op sums the lists `a` and `b` and
replies with `sum`, `diff` (`Σa - Σb`), `times` (`k Σa`) as `"N*2^-1074"`, `lt`, `le`, `nearest`
and `diffNearest` (`nearestDyadic`, `abs_nearestDyadic_sub_le`), `ratUp` and `diffRatUp` (at least
the time, `le_ratUp`; `0` below `0`, which a guaranteed dtype refuses).

`global.timeSetdiff`: the intervals `U` without `(t0, t1)`, `LinearSys.verifyTimeSetdiff`.

## Inputs
* `dops` – dtype operations
* `req` – request: `a`, `b` (lists of scalars, `b` optional), `k` (optional)

## Output
* the response fields, or an error message
-/

-- Authors:       Claude Sonnet 5.5, Claude Opus 5.6
-- Written:       16-December-2026
-- Last update:   23-December-2026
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

/-- The nearest double to the time, as the exact scalar `m * 2^e` that the wire reads. -/
private def aux_nearest (q : ℚ) : String :=
  let d := nearestDyadic q
  showExactDyadic ⟨d.mantissa, d.exponent⟩

/-- `ratUp`; refused at a guaranteed dtype where it is not certainly at least the time. -/
private def aux_ratUp (dops : DtypeOps 𝕋) (q : ℚ) : Except String Json :=
  if dops.guaranteed ∧ !ratUpHolds 𝕋 q then
    throw "exactTime: `ratUp` of a negative time, or of one whose denominator does not fit"
  else pure (Json.str (dops.showExact (ratUp (𝕋 := 𝕋) q)))


/-- An interval of times, a list of two. -/
private def aux_pair (j : Json) : Except String (ℚ × ℚ) := do
  let #[a, b] ← (match j.getArr? with | .ok a => pure a | .error _ => throw "timeSetdiff: a pair")
    | throw "timeSetdiff: an interval of `U` is a list of two times"
  pure (← aux_rat (← scalarField (Json.mkObj [("t", a)]) "t"),
    ← aux_rat (← scalarField (Json.mkObj [("t", b)]) "t"))


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `global.exactTime`: the sums, differences, multiples and comparisons of exact times and their
roundings to a scalar. -/
def handleExactTime (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "exactTime" req ["a", "b", "k"]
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
    ("ratUp", ← aux_ratUp dops a), ("diffRatUp", ← aux_ratUp dops d)]

/-- `global.timeSetdiff`: the parts of the intervals `U` outside of `(t0, t1)`, exactly. -/
def handleTimeSetdiff (req : Json) : Resp := do
  checkFields "timeSetdiff" req ["U", "t0", "t1"]
  let U ← (← arrField req "U").toList.mapM aux_pair
  let t₀ ← aux_rat (← scalarField req "t0")
  let t₁ ← aux_rat (← scalarField req "t1")
  let out := LinearSys.verifyTimeSetdiff U t₀ t₁
  pure [("U", Json.arr (out.toArray.map fun iv =>
    Json.arr #[Json.str (aux_text iv.1), Json.str (aux_text iv.2)]))]

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
