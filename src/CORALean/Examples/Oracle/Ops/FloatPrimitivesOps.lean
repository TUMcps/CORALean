import CORALean.ContDynamics.LinearSys.MatExp.Operations.CorrCoeffLowTightFloat
import CORALean.ContDynamics.LinearSys.MatExp.Operations.ExpRemainderBoundFloat
import CORALean.ContDynamics.LinearSys.MatExp.Operations.FactorialDownFloat
import CORALean.ContDynamics.LinearSys.MatExp.Operations.NormUpperBoundFloat
import CORALean.ContDynamics.LinearSys.MatExp.Operations.PowUpFloat
import CORALean.ContDynamics.LinearSys.MatExp.Operations.TaylorCoeffBoundsFloat
import CORALean.ContSet.Interval.Float.Operations.MatMul
import CORALean.ContSet.Interval.Float.Operations.Power
import CORALean.ContSet.Interval.Float.Operations.Smul
import CORALean.Global.Float.DirectedNear
import CORALean.Examples.Oracle.Ops.OpCommon

/-!
# `floatPrimitives.calls`: the rounded scalars and boxes of the float layer

The float layer's primitives one call at a time, for CORA.cpp's copies of them
(`priv_float_scalars.h`, `priv_krylov_rounding.h`, `scalar_interval.h`). `calls` is a list of
`{"f": name, ...}`; the reply `values` has one value per call, a scalar or a list of them. Matrices
are `n` by `n`, row-major. A scalar is `"m*2^e"`, `null` for NaN, `"inf"` or `"-inf"`; an
interval is `[lo, hi]`. At `nearest` only: CORA.cpp computes these at nearest.
`floatPrimitives.directed`: the directed operations of `scalar_interval.h` on the pairs of two lists
of doubles, at every dtype the same (`DirectedNear.lean`, sound by `DirectedNearSound.lean`).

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
  let box1 := fun (I : Interval (Vec 𝕋 1)) => aux_showList dops [I.inf 0, I.sup 0]
  let iv := fun (name : String) => do
    let (a, b) ← aux_iv dops e name
    pure (⟨fun _ => a, fun _ => b⟩ : Interval (Vec 𝕋 1))
  match ← strField e "f" with
  -- the scalars of the series
  | "factorial" => pure (aux_show dops (MatExp.factorialDown (← nat "k")))
  | "power" => do
    let a ← sc "a"
    unless le zero a do throw "floatPrimitives: `power` bounds `a ^ k` for `a ≥ 0` only"
    pure (aux_show dops (MatExp.powUp (← nat "k") a))
  | "taylorCoeff" => do
    let r ← sc "r"
    unless le zero r do throw "floatPrimitives: `taylorCoeff` holds for `r ≥ 0` only"
    pure (ivPair (MatExp.taylorCoeffBounds r (← nat "k")))
  | "remainderBound" => do
    let nrm ← sc "nrm"
    let eta ← nat "eta"
    unless le zero nrm && decide (ToRat.toRat nrm * 2 ≤ (eta : ℚ) + 2) do
      throw "floatPrimitives: `remainderBound` holds for `0 ≤ nrm` and `nrm / (eta + 2) ≤ 1/2` only"
    pure (aux_show dops (MatExp.expRemainderBound nrm eta))
  | "corrCoeffLowTight" => do
    let i ← nat "i"
    unless 2 ≤ i do throw "floatPrimitives: `corrCoeffLowTight` bounds the coefficient for `i ≥ 2`"
    pure (aux_show dops (MatExp.corrCoeffLowTight i))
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
  -- the intervals of scalars: the box operations of `Interval` in one dimension
  | "plus" => pure (box1 (Interval.plus (← iv "a") (← iv "b")))
  -- the difference and the negation
  | "minus" => pure (box1 (Interval.minus (← iv "a") (← iv "b")))
  | "uminus" => pure (box1 (Interval.uminus (← iv "a")))
  -- the intersection and the product
  | "meet" => pure (box1 (Interval.intersection (← iv "a") (← iv "b")))
  | "times" => pure (box1 (Interval.times (← iv "a") (← iv "b")))
  -- the square, by the integer power
  | "square" => pure (box1 (Interval.power (← iv "a") 2))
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

/-- A double of the wire, as `DirectedNear` takes it; another number is refused. -/
private def aux_double (j : Json) : Except String (Dyadic 53) := do
  match ← scalarField (Json.mkObj [("x", j)]) "x" with
  | .dy ⟨m, e⟩ =>
    -- the nearest double to it, itself
    if e > 1100 ∨ e < -1100 - m.natAbs.log2 then throw "directed: a number out of range"
    let x : Dyadic 53 := ⟨m, e⟩
    let d := nearestDyadic x.toRat
    if d.toRat = x.toRat ∧ |x.toRat| < 2 ^ (1024 : ℤ) then pure d
    else throw "directed: a number that is no double"
  | .decNeg _ _ => throw "directed: a decimal fraction is no double"

/-- A directed result: `null` where the rounded one `r` overflows, `"inf"` or `"-inf"` where the
move does. -/
private def aux_directed (r : ℚ) (x : Dyadic 53) : Json :=
  let top : ℚ := 2 ^ (1024 : ℤ)
  if top ≤ |(nearestDyadic r).toRat| then Json.null
  else if top ≤ x.toRat then Json.str "inf"
  else if x.toRat ≤ -top then Json.str "-inf"
  else Json.str (showExactDyadic ⟨x.mantissa, x.exponent⟩)

/-- `floatPrimitives.directed`: per operation of `scalar_interval.h` its results on the pairs
`(a[i], b[i])`, `null` for NaN; `widen` takes the pair as an interval. -/
def handleDirected (req : Json) : Resp := do
  checkFields "directed" req ["a", "b"]
  let as ← (← arrField req "a").mapM aux_double
  let bs ← (← arrField req "b").mapM aux_double
  if as.size ≠ bs.size then throw "directed: `a` and `b` need one entry per pair each"
  let ps := as.zip bs
  let two (r : ℚ → ℚ → ℚ) (f : Dyadic 53 → Dyadic 53 → Dyadic 53) : Json :=
    Json.arr (ps.map fun (a, b) => aux_directed (r a.toRat b.toRat) (f a b))
  pure [("addUp", two (· + ·) addUpNear), ("addDown", two (· + ·) addDownNear),
    ("subUp", two (· - ·) subUpNear), ("subDown", two (· - ·) subDownNear),
    ("mulUp", two (· * ·) mulUpNear), ("mulDown", two (· * ·) mulDownNear),
    ("divDown", Json.arr (ps.map fun (a, b) => match divDownNear a b with
      | some q => aux_directed (a.toRat / b.toRat) q
      | none => Json.null)),
    ("widen", Json.arr (ps.map fun (a, b) =>
      let I := widenNear (a, b)
      Json.arr #[aux_directed 0 I.1, aux_directed 0 I.2]))]

/-- Every op of this file, without the `floatPrimitives.` prefix. -/
def floatPrimitivesOpNames : List String := ["calls", "directed"]

/-- `op` of `floatPrimitives.`, run; `none` for a name this file does not serve. -/
@[noinline, nospecialize]
def handleFloatPrimitivesOp (dops : DtypeOps 𝕋) (op : String) (req : Json) : Option Resp :=
  match op with
  | "calls" => some (handleFloatPrimitives dops req)
  | "directed" => some (handleDirected req)
  | _ => none

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
