import CORALean.NN.Operations.LineJacobianDoubledFloat
import CORALean.NN.Operations.SecantLineJacobianFloat
import CORALean.NN.Operations.SinghLineJacobianFloat
import CORALean.NN.Operations.SquareLineJacobianFloat
import CORALean.Examples.Oracle.Ops.LineMargins
import CORALean.Examples.Oracle.Ops.OpCommon
import CORALean.Examples.Oracle.Codec

/-!
# The op `nnLayer.lineJacobian`

The derivatives of an activation's line on `[l, u]` in `l` and `u`, neuron by neuron: the square's
(`squareLineJacobianFloat_outer`), and for the sigmoid and tanh Singh's line
(`singhLineJacobianFloat_outer`) or the secant's (`secantLineJacobianFloat_outer`), tanh's as the
sigmoid's on the doubled range (`LineJacobian.Holds.doubledFloat`). The hypotheses of the theorems
are checked, and a request that does not meet them is an error.

## Inputs
* `dops` – dtype operations
* `req` – request

## Output
* the response fields, or an error message
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The sigmoid's or tanh's derivatives at one neuron, after the checks the theorems ask for. -/
private def aux_sigmoidal (tanh singh : Bool) (k : ℕ) (l u : 𝕋) :
    Except String (LineJacobian (Bracket 𝕋)) := do
  let op := "lineJacobian"
  -- 1. tanh's range doubled, which no rounding may change
  let twice (x : 𝕋) : Except String 𝕋 := do
    let y := FloatOps.addUp x x
    if !FloatOps.le y (FloatOps.addDown x x) then throw s!"{op}: a doubled bound is rounded"
    pure y
  let a ← if tanh then twice l else pure l
  let b ← if tanh then twice u else pure u
  -- 2. a width above zero
  if !FloatOps.ltStrict FloatOps.zero (subDown b a) then
    throw s!"{op}: `l` must be below `u`"
  -- 3. the sigmoid's derivatives, tanh's from them
  let J := if singh then singhLineJacobianFloat k a b else secantLineJacobianFloat k bandMargin a b
  pure (if tanh then J.doubledFloat else J)


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The derivatives of the line of `kind` at every neuron's box `[l i, u i]`. -/
def lineJacobianOp (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  let op := "lineJacobian"
  checkFields op req ["kind", "method", "l", "u", "k"]
  let ⟨n, l⟩ ← parseVecDyn dops.readExact (← field req "l")
  let u ← parseVecFixed dops.readExact n (← field req "u")
  let kind ← strField req "kind"
  -- one neuron's
  let run : 𝕋 → 𝕋 → Except String (LineJacobian (Bracket 𝕋)) ← match kind with
    | "square" => do
      if (fieldOpt req "method").isSome ∨ (fieldOpt req "k").isSome then
        throw s!"{op}: `method` and `k` are for `sigmoid` and `tanh`, not `square`"
      pure fun l u => pure (squareLineJacobianFloat l u)
    | "sigmoid" | "tanh" => do
      let k ← natField req "k"
      let method ← strField req "method"
      if method ∉ ["singh", "bounds"] then
        throw s!"{op}: `method` must be singh or bounds, not `{method}`"
      pure (aux_sigmoidal (kind == "tanh") (method == "singh") k)
    | _ => throw s!"{op}: `kind` must be square, sigmoid or tanh, not `{kind}`"
  let J := (← (List.finRange n).mapM fun i => run (l i) (u i)).toArray
  -- a column of brackets for each of the six
  let column (part : LineJacobian (Bracket 𝕋) → Bracket 𝕋) :=
    let v := J.map part
    printIntervalVec dops.showExact (n := v.size) ⟨fun i => v[i].lo, fun i => v[i].hi⟩
  pure [("slope_l", column (·.slopeL)), ("slope_u", column (·.slopeU)),
    ("offset_l", column (·.offsetL)), ("offset_u", column (·.offsetU)),
    ("error_l", column (·.errorL)), ("error_u", column (·.errorU))]

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
