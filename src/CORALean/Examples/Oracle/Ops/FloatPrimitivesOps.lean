import CORALean.ContDynamics.LinearSys.MatExp.Operations.CorrCoeffLowTightFloat
import CORALean.ContDynamics.LinearSys.MatExp.Operations.ExpRemainderBoundFloat
import CORALean.ContDynamics.LinearSys.MatExp.Operations.FactorialDownFloat
import CORALean.ContDynamics.LinearSys.MatExp.Operations.NormUpperBoundFloat
import CORALean.ContDynamics.LinearSys.MatExp.Operations.PowUpFloat
import CORALean.ContDynamics.LinearSys.MatExp.Operations.TaylorCoeffBoundsFloat
import CORALean.ContSet.Interval.Float.Operations.MatMul
import CORALean.ContSet.Interval.Float.Operations.Power
import CORALean.ContSet.Interval.Float.Operations.Smul
import CORALean.Examples.Oracle.Ops.OpCommon

/-!
# `floatPrimitives.calls`: the rounded scalars and boxes of the float layer

The float layer's primitives one call at a time, for CORA.cpp's copies of them
(`priv_float_scalars.h`, `priv_krylov_rounding.h`, `scalar_interval.h`). `calls` is a list of
`{"f": name, ...}`; the reply `values` has one value per call, a scalar or a list of them. Matrices
are `n` by `n`, row-major. A scalar is `"m*2^e"`, `null` for NaN, `"inf"` or `"-inf"`; an
interval is `[lo, hi]`. At `nearest` only: CORA.cpp computes these at nearest.

## Inputs
* `dops` – dtype operations
* `req` – request

## Output
* the response fields, or an error message
-/

-- Authors:       Claude Opus 5.5, Claude Sonnet 5.5
-- Written:       16-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float FloatOps
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A scalar of the wire: `null` is NaN, `"inf"` and `"-inf"` the infinities. -/
private def aux_readScalar (dops : DtypeOps 𝕋) (name : String) (j : Json) : Except String 𝕋 :=
  match j with
  | Json.null => pure (divUp zero zero)
  | Json.str "inf" => pure (divUp one zero)
  | Json.str "-inf" => pure (neg (divUp one zero))
  | _ => do dops.readExact name (← scalarField (Json.mkObj [(name, j)]) name)

/-- A scalar for the wire. -/
private def aux_show (dops : DtypeOps 𝕋) (x : 𝕋) : Json :=
  let inf : 𝕋 := divUp one zero
  if ToRat.isNaN x then Json.null
  else if le inf x then Json.str "inf"
  else if le x (neg inf) then Json.str "-inf"
  else Json.str (dops.showExact x)

/-- A list of scalars for the wire. -/
private def aux_showList (dops : DtypeOps 𝕋) (v : List 𝕋) : Json :=
  Json.arr (v.map (aux_show dops)).toArray

/-- A field scalar. -/
private def aux_sc (dops : DtypeOps 𝕋) (e : Json) (name : String) : Except String 𝕋 := do
  aux_readScalar dops name (← field e name)

/-- A field list of scalars. -/
private def aux_list (dops : DtypeOps 𝕋) (e : Json) (name : String) : Except String (Array 𝕋) := do
  (← arrField e name).mapM (aux_readScalar dops name)

/-- A field interval `[lo, hi]`. -/
private def aux_iv (dops : DtypeOps 𝕋) (e : Json) (name : String) : Except String (𝕋 × 𝕋) := do
  let v ← aux_list dops e name
  if v.size = 2 then pure (v.getD 0 zero, v.getD 1 zero)
  else throw s!"floatPrimitives: `{name}` must be an interval [lo, hi]"

/-- A field matrix of `n` by `n` entries, row-major. -/
private def aux_mat (dops : DtypeOps 𝕋) (e : Json) (n : ℕ) (name : String) :
    Except String (Mat 𝕋 n n) := do
  let v ← aux_list dops e name
  if v.size = n * n then pure fun i j => v.getD (i.val * n + j.val) zero
  else throw s!"floatPrimitives: `{name}` must have n * n entries"

/-- A matrix for the wire, row-major. -/
private def aux_showMat (dops : DtypeOps 𝕋) {n : ℕ} (M : Mat 𝕋 n n) : Json :=
  aux_showList dops ((List.finRange n).flatMap fun i => (List.finRange n).map fun j => M i j)

/-- The value of one call. -/
private def aux_call (dops : DtypeOps 𝕋) (e : Json) : Except String Json := do
  let sc := aux_sc dops e
  let nat := natField e
  let ivPair := fun (I : Interval 𝕋) => aux_showList dops [I.inf, I.sup]
  let pair := fun (a b : 𝕋) => aux_showList dops [a, b]
  match ← strField e "f" with
  -- the scalars of the series
  | "factorial" => pure (aux_show dops (MatExp.factorialDown (← nat "k")))
  | "power" => pure (aux_show dops (MatExp.powUp (← nat "k") (← sc "a")))
  | "taylorCoeff" => pure (ivPair (MatExp.taylorCoeffBounds (← sc "r") (← nat "k")))
  | "remainderBound" => pure (aux_show dops (MatExp.expRemainderBound (← sc "nrm") (← nat "eta")))
  | "corrCoeffLowTight" => pure (aux_show dops (MatExp.corrCoeffLowTight (← nat "i")))
  | "halved" => pure (aux_show dops (half^[← nat "s"] (← sc "a")))
  -- the matrices
  | "normUpperBound" =>
    let n ← nat "n"
    let A : Interval (Mat 𝕋 n n) := ⟨← aux_mat dops e n "inf", ← aux_mat dops e n "sup"⟩
    pure (aux_show dops (MatExp.normUpperBound A))
  | "smul" =>
    let n ← nat "n"
    let A : Interval (Mat 𝕋 n n) := ⟨← aux_mat dops e n "inf", ← aux_mat dops e n "sup"⟩
    let I := Interval.smul (← sc "lo") (← sc "hi") A
    pure (Json.arr #[aux_showMat dops I.inf, aux_showMat dops I.sup])
  | "intervalMatMul" =>
    let n ← nat "n"
    let I := Interval.matMul ⟨← aux_mat dops e n "Ainf", ← aux_mat dops e n "Asup"⟩
      ⟨← aux_mat dops e n "Binf", ← aux_mat dops e n "Bsup"⟩
    pure (Json.arr #[aux_showMat dops I.inf, aux_showMat dops I.sup])
  | "matMul" =>
    let n ← nat "n"
    pure (aux_showMat dops (matMulUp (← aux_mat dops e n "L") (← aux_mat dops e n "R")))
  -- the exact choices and the sums
  | "absolute" => pure (aux_show dops (absolute (← sc "a")))
  | "maximum" => pure (aux_show dops (maximum (← sc "a") (← sc "b")))
  | "minimum" => pure (aux_show dops (minimum (← sc "a") (← sc "b")))
  | "half" => pure (aux_show dops (half (← sc "a")))
  | "maximumOver" =>
    let v ← aux_list dops e "x"
    pure (aux_show dops (maximumOver fun i : Fin v.size => v.getD i.val zero))
  | "sum" =>
    let v ← aux_list dops e "x"
    pure (aux_show dops (sumUp fun i : Fin v.size => v.getD i.val zero))
  -- the intervals of scalars: the bounds of the box operations of `Interval`
  | "plus" =>
    let (a, b) ← aux_iv dops e "a"
    let (c, d) ← aux_iv dops e "b"
    pure (pair (addDown a c) (addUp b d))
  -- the difference and the negation
  | "minus" =>
    let (a, b) ← aux_iv dops e "a"
    let (c, d) ← aux_iv dops e "b"
    pure (pair (subDown a d) (subUp b c))
  | "uminus" =>
    let (a, b) ← aux_iv dops e "a"
    pure (pair (neg b) (neg a))
  -- the intersection and the product
  | "meet" =>
    let (a, b) ← aux_iv dops e "a"
    let (c, d) ← aux_iv dops e "b"
    pure (pair (maximum a c) (minimum b d))
  | "times" =>
    let (a, b) ← aux_iv dops e "a"
    let (c, d) ← aux_iv dops e "b"
    pure (pair (Interval.mulLo a b c d) (Interval.mulHi a b c d))
  -- the square, by the integer power
  | "square" =>
    let (a, b) ← aux_iv dops e "a"
    let I := Interval.power (n := 1) ⟨fun _ => a, fun _ => b⟩ 2
    pure (pair (I.inf 0) (I.sup 0))
  -- anything else
  | f => throw s!"floatPrimitives: no primitive `{f}`"


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `floatPrimitives.calls`: the value of each call. -/
def handleFloatPrimitives (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "floatPrimitives" req ["calls"]
  if dops.guaranteed then
    throw s!"floatPrimitives: not served at the guaranteed dtype `{dops.label}`: CORA.cpp's copies \
      compute at nearest; use dtype `nearest`"
  pure [("values", Json.arr (← (← arrField req "calls").mapM (aux_call dops)))]

/-- Every op of this file, without the `floatPrimitives.` prefix. -/
def floatPrimitivesOpNames : List String := ["calls"]

/-- `op` of `floatPrimitives.`, run; `none` for a name this file does not serve. -/
@[noinline, nospecialize]
def handleFloatPrimitivesOp (dops : DtypeOps 𝕋) (op : String) (req : Json) : Option Resp :=
  match op with
  | "calls" => some (handleFloatPrimitives dops req)
  | _ => none

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
