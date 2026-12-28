import CORALean.ContDynamics.NonlinearSys.Operations.DynExprEvalTaylm
import CORALean.ContSet.Conversion.Float.Operations.PolyZonotope_to_ConPolyZono
import CORALean.ContSet.Conversion.Float.Operations.PolyZonotope_to_TaylmCora
import CORALean.ContSet.Conversion.Float.Operations.Taylm_to_PolyZonotopeCora
import CORALean.ContSet.Taylm.Float.Operations.Affine
import CORALean.ContSet.Taylm.Float.Operations.Basic
import CORALean.ContSet.Taylm.Float.Operations.BoundDot
import CORALean.ContSet.Taylm.Float.Operations.BoundsMono
import CORALean.ContSet.Taylm.Float.Operations.DetMerged
import CORALean.ContSet.Taylm.Float.Operations.DivScalar
import CORALean.ContSet.Taylm.Float.Operations.ElemLagrange
import CORALean.ContSet.Taylm.Float.Operations.FromRange
import CORALean.ContSet.Taylm.Float.Operations.OptBernsteinTensor
import CORALean.ContSet.Taylm.Float.Operations.OptBnbAdvAppend
import CORALean.ContSet.Taylm.Float.Operations.OptBnbInPlace
import CORALean.ContSet.Taylm.Float.Operations.PlusScalar
import CORALean.ContSet.Taylm.Float.Operations.PowBinary
import CORALean.ContSet.Taylm.Float.Operations.ProdMerged
import CORALean.ContSet.Taylm.Float.Operations.RdivideLagrange
import CORALean.ContSet.Taylm.Float.Operations.ReexpandMerged
import CORALean.ContSet.Taylm.Float.Operations.RepresentsaEmptySet
import CORALean.ContSet.Taylm.Float.Operations.RepresentsaPoint
import CORALean.ContSet.Taylm.Float.Operations.Scale
import CORALean.Examples.Oracle.Codec
import CORALean.Examples.Oracle.Ops.ConPolyZonoOps
import CORALean.Examples.Oracle.Ops.NonlinearSysOps
import CORALean.Examples.Oracle.Ops.OpCommon
import CORALean.Examples.Oracle.Ops.PolyZonotopeHash

/-!
# The Taylor-model ops: CORA's `taylm` arithmetic as CORA.cpp computes it

CORA.cpp's `Taylm` methods over the float definitions `taylm.md` links, terms in map order; a model
is `{"vars", "maxOrder", "terms": [{"c", "e"}], "rem"}`, a reply adds `"Ierr"`, read again. Served:
`plus`, `minus`, `times` (`Q` or `s`), `uminus`, `uplus`, `power` (`k`), `interval`, `constant`,
`fromRange`, `fromZonotope`, `fromInterval`, `sum`, `prod`, `trace`, `det` (`A`), `evaluate`,
`sin`, ..., `sqrt`, `rdivide`, `mrdivide`, `empty` (`n`), `representsa`, `supportFunc`. At `nearest`
only: `affine`, `fromPolyZonotope`, `polyZonotope`, `conPolyZono`. Out of a domain, an error.

## Inputs
* none

## Output
* the names of the ops served, or the response fields of an op
-/

-- Authors:       Claude Opus 5.5, Claude Opus 5.6
-- Written:       20-November-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A Taylor model of the number of variables read off the request. -/
private structure DynTaylm (𝕋 : Type) [FloatOps 𝕋] where
  n : Nat
  T : Taylm 𝕋 n

/-- The interval `{"inf", "sup"}` of scalars in field `name`. -/
private def aux_scalarInterval (dops : DtypeOps 𝕋) (j : Json) (name : String) :
    Except String (Interval 𝕋) := do
  let I ← field j name
  pure ⟨← dops.readExact name (← scalarField I "inf"),
    ← dops.readExact name (← scalarField I "sup")⟩

/-- The model `j` of `n` variables. -/
private def aux_parseFixed (dops : DtypeOps 𝕋) (n : Nat) (j : Json) :
    Except String (Taylm 𝕋 n) := do
  let terms ← (← arrField j "terms").toList.mapM fun t => do
    let c ← dops.readExact "c" (← scalarField t "c")
    let e ← natArrField t "e"
    if h : e.size = n then pure (c, fun k : Fin n => e[k.val]'(h ▸ k.isLt))
    else throw s!"a term has {e.size} exponents, the model {n} variables"
  -- the error box of a reply sent back; a model built by the client has none
  let err : Interval 𝕋 ← match fieldOpt j "Ierr" with
    | some _ => aux_scalarInterval dops j "Ierr"
    | none => pure ⟨FloatOps.zero, FloatOps.zero⟩
  pure ⟨terms, ← aux_scalarInterval dops j "rem", err, ← natField j "maxOrder"⟩

/-- The model `j`, its number of variables from `vars`. -/
private def aux_parse (dops : DtypeOps 𝕋) (j : Json) : Except String (DynTaylm 𝕋) := do
  let n ← natField j "vars"
  pure ⟨n, ← aux_parseFixed dops n j⟩

/-- A model as JSON. -/
private def aux_model (dops : DtypeOps 𝕋) {n : Nat} (T : Taylm 𝕋 n) : Json :=
  let s := fun x : 𝕋 => Json.str (dops.showExact x)
  let I := fun J : Interval 𝕋 => Json.mkObj [("inf", s J.inf), ("sup", s J.sup)]
  Json.mkObj [("vars", Lean.toJson n), ("maxOrder", Lean.toJson T.maxOrder),
    ("terms", Json.arr (T.terms.toArray.map fun a => Json.mkObj
      [("c", s a.1), ("e", Lean.toJson (Array.ofFn a.2))])),
    ("rem", I T.rem), ("Ierr", I T.I_error)]

/-- One model per coordinate as a JSON array. -/
private def aux_array (dops : DtypeOps 𝕋) {n : Nat} (T : Fin n → Taylm 𝕋 n) : Json :=
  Json.arr ((List.finRange n).toArray.map fun i => aux_model dops (T i))

/-- A model as the response. -/
private def aux_print (dops : DtypeOps 𝕋) {n : Nat} (T : Taylm 𝕋 n) : List (String × Json) :=
  [("T", aux_model dops T)]

/-- The elementary functions of `Taylm.elemLagrange`, by their op names. -/
private def aux_function : String → Option Taylm.TaylorFunction
  | "sin" => some .sin
  | "cos" => some .cos
  | "tan" => some .tan
  | "exp" => some .exp
  | "log" => some .log
  | "asin" => some .asin
  | "acos" => some .acos
  | "atan" => some .atan
  | "sinh" => some .sinh
  | "cosh" => some .cosh
  | "tanh" => some .tanh
  | "sqrt" => some .sqrt
  | _ => none

/-- The models of the array `js`, at least one, all of the first one's variables. -/
private def aux_parseList (dops : DtypeOps 𝕋) (op : String) (js : List Json) :
    Except String (Σ n : Nat, Σ m : Nat, Fin (m + 1) → Taylm 𝕋 n) := do
  match js with
  | [] => throw s!"{op}: needs at least one model"
  | j :: rest =>
    let d ← aux_parse dops j
    let L ← rest.mapM fun q => do
      if (← natField q "vars") ≠ d.n then throw s!"{op}: the models must have the same variables"
      aux_parseFixed dops d.n q
    pure ⟨d.n, L.length, fun i => (d.T :: L).getD i.val d.T⟩

/-- The square matrix of models `A`, an array of rows, all of the first model's variables. -/
private def aux_parseMatrix (dops : DtypeOps 𝕋) (op : String) (req : Json) :
    Except String (Σ n : Nat, Σ d : Nat, Fin (d + 1) → Fin (d + 1) → Taylm 𝕋 n) := do
  let rows := (← arrField req "A").toList
  let cells ← rows.mapM fun r => do
    match r with
    | Json.arr a => pure a.toList
    | _ => throw s!"{op}: `A` is an array of rows, each an array of models"
  if cells.any (·.length ≠ rows.length) then throw s!"{op}: `A` must be square"
  let ⟨n, m, T⟩ ← aux_parseList dops op cells.flatten
  let d := rows.length - 1
  pure ⟨n, d, fun i j => if h : i.val * (d + 1) + j.val < m + 1 then T ⟨_, h⟩ else T 0⟩

/-- `taylm.fromPolyZonotope`: CORA.cpp's `Taylm::from_poly_zonotope` (`PolyZonotope.taylmCora`),
the models of the coordinates over the factors and then the independent generators; they hold the
set (`PolyZonotope.taylmCora_contains`). -/
private def aux_fromPolyZonotope (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "fromPolyZonotope" req ["P", "maxOrder"]
  let pj ← field req "P"
  let ⟨n, _⟩ ← parseVecDyn dops.readExact (← field pj "c")
  let pZ ← parsePolyZonotopeFixed dops.readExact n pj
  -- CORA.cpp's default order is 6
  let N ← match fieldOpt req "maxOrder" with
    | some _ => natField req "maxOrder"
    | none => pure 6
  if N = 0 then throw "fromPolyZonotope: maxOrder must be at least 1"
  let T := PolyZonotope.taylmCora N pZ
  pure [("T", Json.arr ((List.finRange n).toArray.map fun i => aux_model dops (T i)))]

/-- `taylm.polyZonotope`, `taylm.conPolyZono`: `Taylm.polyZonotopeCora` over the identifiers `1..k`
without its zero independent generators, and that set without constraint rows; both hold the models
(`Taylm.polyZonotopeCora_contains`). -/
private def aux_toSet (dops : DtypeOps 𝕋) (op : String) (req : Json) : Resp := do
  checkFields op req ["T"]
  let ⟨k, _, T⟩ ← aux_parseList dops op (← arrField req "T").toList
  let P := PolyZonotope.nonzeroIndepGens (Taylm.polyZonotopeCora T (hashedColumnOrder #[]))
  if op == "polyZonotope" then
    pure [("P", printPolyZonotopeIds dops.showExact P.materialise
      ((Array.range k).map (· + 1)))]
  else pure [("cPZ", printConPolyZono dops.showExact (PolyZonotope.conPolyZono P).materialise)]

/-- The tuning parameters of the interval functions, ignored at `nearest`, which computes the
functions itself. -/
private def aux_pk : Nat × Nat := (26, 26)

/-- The second operand: a model `Q` of the same variables, or a number `s`. -/
private def aux_operand (dops : DtypeOps 𝕋) (op : String) (n : Nat) (req : Json) :
    Except String (Taylm 𝕋 n ⊕ 𝕋) :=
  match fieldOpt req "Q", fieldOpt req "s" with
  | some q, none => do
    let m ← natField q "vars"
    if m ≠ n then throw s!"{op}: the models have {n} and {m} variables"
    pure (.inl (← aux_parseFixed dops n q))
  | none, some _ => do pure (.inr (← dops.readExact "s" (← scalarField req "s")))
  | _, _ => throw s!"{op}: needs exactly one of `Q` and `s`"

/-- The range of a model by the request's `method`: the monomial bounds, branch and bound without
or with the re-expansion, or the Bernstein coefficients. -/
private def aux_bounds (dops : DtypeOps 𝕋) (d : DynTaylm 𝕋) (req : Json) :
    Except String (Interval 𝕋) := do
  let method ← match fieldOpt req "method" with
    | none => pure "int"
    | some _ => strField req "method"
  let search : Except String (𝕋 × Nat) := do
    pure (← scalarOrDefault dops req "eps" 1 (-10), ← natOrDefault req "fuel" 100000)
  let settled : Option (Interval 𝕋) → Except String (Interval 𝕋)
    | some I => pure I
    | none => throw s!"interval: `{method}` did not settle within `fuel` steps"
  match method with
  | "int" => pure d.T.boundsMono
  | "bnb" => let (eps, fuel) ← search; settled (d.T.optBnbInPlace eps fuel)
  | "bnbAdv" => let (eps, fuel) ← search; settled (d.T.optBnbAdvAppend eps fuel)
  -- the grid of the Bernstein coefficients has `(N + 1) ^ n` points
  | "bernstein" =>
    let N : Nat := (d.T.terms.map fun a => Finset.univ.sup a.2).foldr max 0
    if (N + 1) ^ d.n > 20000 then throw "interval: more than 20000 Bernstein coefficients"
    pure d.T.optBernsteinTensor
  | m => throw s!"interval: no method `{m}`, one of int, bnb, bnbAdv, bernstein"


/-- `taylm.rangeTrig` (`cosine`, tuning `p`; `Taylm.rangeTrig_mem`) and `taylm.rangePow` (exponent
`j`; `Taylm.rangePow_mem`) of every coordinate of the box `I`: the ranges `R`. -/
private def aux_ranges (dops : DtypeOps 𝕋) (op : String) (req : Json) : Resp := do
  checkFields op req (if op = "rangeTrig" then ["I", "cosine", "p"] else ["I", "j"])
  let ⟨_, I⟩ ← parseBox dops.readExact (← field req "I")
  -- a range has its ends in order
  if !(List.finRange _).all fun i => FloatOps.le (I.inf i) (I.sup i) then
    throw s!"{op}: `I` is empty"
  let f ← if op = "rangeTrig" then do
      let p ← natField req "p"
      match (← field req "cosine").getBool? with
      | .ok c => pure (Taylm.rangeTrig p c)
      | .error _ => throw "rangeTrig: `cosine` must be a boolean"
    else do
      let j ← natField req "j"
      if 4096 < j then throw "rangePow: `j` is at most 4096"
      pure fun a => Taylm.rangePow a j
  let R := Vector.ofFn fun i => f ⟨I.inf i, I.sup i⟩
  pure [("R", printIntervalVec dops.showExact ⟨fun i => (R.get i).inf, fun i => (R.get i).sup⟩)]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Every op of `taylm.`, without the prefix. -/
def taylmOpNames : List String :=
  ["build", "plus", "minus", "uminus", "uplus", "times", "power", "interval", "reexpand",
    "constant",
    "fromRange", "sin", "cos", "tan", "exp", "log", "asin", "acos", "atan", "sinh", "cosh",
    "tanh", "sqrt", "rdivide", "mrdivide", "sum", "prod", "trace", "det", "affine",
    "fromPolyZonotope", "fromZonotope", "fromInterval",
    "evaluate", "polyZonotope", "conPolyZono", "empty", "rangeTrig", "rangePow",
    "representsa", "supportFunc"]

/-- `taylm.representsa` (`emptySet` or `point`, `true` proves it) and `taylm.supportFunc` (the
`upper` bound of `dir · x` over the range, or the `lower` one, `Taylm.boundDot`, which adds the
scaled models merging equal monomials). -/
private def aux_query (dops : DtypeOps 𝕋) (op : String) (req : Json) : Resp := do
  checkFields op req (if op = "representsa" then ["T", "type"] else ["T", "dir", "type"])
  let ⟨_, k, T⟩ ← aux_parseList dops op (← arrField req "T").toList
  if op = "representsa" then
    match ← strField req "type" with
    | "emptySet" => valueBool (Taylm.representsa_emptySet T)
    | "point" => valueBool (Taylm.representsa_point T)
    | t => throw s!"representsa: `type` must be emptySet or point, not `{t}`"
  else
    let a ← parseVecFixed dops.readExact (k + 1) (← field req "dir")
    let upper := fun (a : Vec 𝕋 (k + 1)) => (Taylm.boundDot
      (c := Real.HPolytope.rowLin (toRealMat (fun (_ : Fin 1) => a)) 0) a T fun _ => rfl).val
    match (← fieldOpt req "type" |>.mapM fun j => j.getStr?).getD "upper" with
    | "upper" => valueScalar dops.showExact (upper a)
    | "lower" => valueScalar dops.showExact (FloatOps.neg (upper (-a)))
    | t => throw s!"supportFunc: `type` must be upper or lower, not `{t}`"

/-- `op` of `taylm.`, run; `none` for a name this file does not serve. -/
@[noinline, nospecialize]
def handleTaylmOp (dops : DtypeOps 𝕋) (op : String) (req : Json) : Option Resp :=
  match op with
  | "plus" => some (do
    checkFields op req ["T", "Q", "s"]
    let d ← aux_parse dops (← field req "T")
    match ← aux_operand dops op d.n req with
    | .inl Q => pure (aux_print dops (d.T.plusMerged Q))
    | .inr s => pure (aux_print dops (d.T.plusScalar s)))
  | "minus" => some (do
    checkFields op req ["T", "Q", "s"]
    let d ← aux_parse dops (← field req "T")
    match ← aux_operand dops op d.n req with
    | .inl Q => pure (aux_print dops (d.T.minusMerged Q))
    | .inr s => pure (aux_print dops (d.T.plusScalar (FloatOps.neg s))))
  -- the negation and the model itself
  | "uminus" => some (do
    checkFields op req ["T"]
    let d ← aux_parse dops (← field req "T")
    pure (aux_print dops d.T.uminus))
  | "uplus" => some (do
    checkFields op req ["T"]
    let d ← aux_parse dops (← field req "T")
    pure (aux_print dops d.T.uplus))
  -- the product with a model needs the order it is truncated at
  | "times" => some (do
    checkFields op req ["T", "Q", "s", "maxOrder"]
    let d ← aux_parse dops (← field req "T")
    match ← aux_operand dops op d.n req with
    | .inl Q => pure (aux_print dops (Taylm.timesMerged (← natField req "maxOrder") d.T Q))
    | .inr s =>
      if (fieldOpt req "maxOrder").isSome then throw "times: `maxOrder` goes with `Q` only"
      pure (aux_print dops (d.T.scale s)))
  | "power" => some (do
    checkFields op req ["T", "k"]
    let d ← aux_parse dops (← field req "T")
    pure (aux_print dops (d.T.powBinary (← natField req "k"))))
  | "interval" => some (do
    checkFields op req ["T", "method", "eps", "fuel"]
    let d ← aux_parse dops (← field req "T")
    let B ← aux_bounds dops d req
    let I : Interval (Vec 𝕋 1) := ⟨fun _ => B.inf, fun _ => B.sup⟩
    pure [("I", printIntervalVec dops.showExact I)])
  -- the models of a box as the constructor stores them, and the range of each
  | "build" => some (do
    checkFields op req ["I", "maxOrder"]
    let ⟨n, I⟩ ← parseBox dops.readExact (← field req "I")
    let T := I.taylm (← natField req "maxOrder")
    let B := fun i => (T i).boundsMono
    pure [("T", aux_array dops T),
      ("R", printIntervalVec dops.showExact (⟨fun i => (B i).inf, fun i => (B i).sup⟩ :
        Interval (Vec 𝕋 n)))])
  -- the model over a sub-box
  | "reexpand" => some (do
    checkFields op req ["T", "m", "r"]
    let d ← aux_parse dops (← field req "T")
    let m ← parseVecFixed dops.readExact d.n (← field req "m")
    let r ← parseVecFixed dops.readExact d.n (← field req "r")
    if !((List.finRange d.n).all fun k => FloatOps.le (FloatOps.addUp (absolute (m k))
        (absolute (r k))) FloatOps.one) then
      throw "reexpand: the box must lie in [-1, 1], |m| + |r| <= 1 rounded up"
    pure (aux_print dops (d.T.reexpandMerged m r)))
  -- the constructors CORA.cpp's network evaluation builds a neuron from
  | "constant" => some (do
    checkFields op req ["c", "vars", "maxOrder"]
    let c ← dops.readExact "c" (← scalarField req "c")
    let N ← natField req "maxOrder"
    pure (aux_print dops (Taylm.constSparse (← natField req "vars") c N)))
  | "fromRange" => some (do
    checkFields op req ["lo", "hi", "vars", "maxOrder"]
    let lo ← dops.readExact "lo" (← scalarField req "lo")
    let hi ← dops.readExact "hi" (← scalarField req "hi")
    if !(FloatOps.le lo hi) then throw "fromRange: needs lo <= hi"
    pure (aux_print dops
      (Taylm.fromRange (← natField req "vars") lo hi (← natField req "maxOrder"))))
  -- the lists and matrices of models
  | "sum" => some (do
    checkFields op req ["T"]
    let ⟨_, _, T⟩ ← aux_parseList dops op (← arrField req "T").toList
    pure (aux_print dops (Taylm.sumMerged T)))
  | "prod" => some (do
    checkFields op req ["T"]
    let ⟨_, _, T⟩ ← aux_parseList dops op (← arrField req "T").toList
    pure (aux_print dops (Taylm.prodMerged T)))
  | "trace" => some (do
    checkFields op req ["A"]
    let ⟨_, _, A⟩ ← aux_parseMatrix dops op req
    pure (aux_print dops (Taylm.traceMerged A)))
  | "det" => some (do
    checkFields op req ["A"]
    let ⟨_, _, A⟩ ← aux_parseMatrix dops op req
    pure (aux_print dops (Taylm.detMerged A)))
  -- CORA.cpp's quotients: `T / Q`, `T / s` and `s / Q`
  | "rdivide" | "mrdivide" => some (do
    checkFields op req ["T", "Q", "s"]
    match fieldOpt req "T", fieldOpt req "Q", fieldOpt req "s" with
    -- a model by a model: the product with the model of `1 / Q`
    | some t, some _, none => do
      let d ← aux_parse dops t
      match ← aux_operand dops op d.n req with
      | .inl Q => match Taylm.rdivideLagrange aux_pk.1 aux_pk.2 d.T Q with
        | some R => pure (aux_print dops R)
        | none => throw s!"{op}: the range of the divisor holds 0"
      | .inr _ => throw s!"{op}: needs exactly two of `T`, `Q` and `s`"
    -- a model by a number: `Taylm.divScalar`
    | some t, none, some _ => do
      let d ← aux_parse dops t
      let s ← dops.readExact "s" (← scalarField req "s")
      match d.T.divScalar s with
      | some R => pure (aux_print dops R)
      | none => throw s!"{op}: the divisor must not be 0"
    -- a number by a model: the model of `1 / Q` scaled by `s`
    | none, some q, some _ => do
      let d ← aux_parse dops q
      let s ← dops.readExact "s" (← scalarField req "s")
      match Taylm.elemLagrange aux_pk.1 aux_pk.2 .inverse d.T with
      | some R => pure (aux_print dops (R.scale s))
      | none => throw s!"{op}: the range of the divisor holds 0"
    | _, _, _ => throw s!"{op}: needs exactly two of `T`, `Q` and `s`")
  -- affine arithmetic: the models of order 1 of a box, which hold it
  | "affine" => some (do
    checkFields op req ["I"]
    let b ← parseBox dops.readExact (← field req "I")
    if (List.finRange b.n).any fun i => !FloatOps.le (b.I.inf i) (b.I.sup i) then
      throw s!"{op}: the box must not be empty"
    let Y := Taylm.affine b.I
    pure [("Y", Json.arr ((List.finRange b.n).toArray.map fun i => aux_model dops (Y i)))])
  -- the conversions from and to the sets
  | "fromPolyZonotope" => some (aux_fromPolyZonotope dops req)
  -- the models of the coordinates over the generators' variables, the terms not merged
  | "fromZonotope" => some (do
    checkFields op req ["Z", "maxOrder"]
    let d ← parseZonotope dops.readExact (← field req "Z")
    let T := Zonotope.taylm d.Z (← natField req "maxOrder")
    pure [("T", Json.arr ((List.finRange d.n).toArray.map fun i => aux_model dops (T i)))])
  -- a box, each coordinate its center plus its radius times its variable
  | "fromInterval" => some (do
    checkFields op req ["I", "maxOrder"]
    let ⟨_, I⟩ ← parseBox dops.readExact (← field req "I")
    let T := I.taylm (← natField req "maxOrder")
    pure [("T", aux_array dops T)])
  -- a tree of the dynamics at one model per variable
  | "evaluate" => some (do
    checkFields op req ["f", "x", "p"]
    let ⟨_, m, F⟩ ← aux_parseList dops op (← arrField req "x").toList
    let e ← parseDynExpr dops (m + 1) 0 (← field req "f")
    match e.evalTaylm (← natField req "p") (F 0).maxOrder F with
    | some R => pure (aux_print dops R)
    | none => throw "evaluate: an operation is not certified regular on the ranges of its operands")
  | "polyZonotope" | "conPolyZono" => some (aux_toSet dops op req)
  | "empty" => some (do
    checkFields op req ["n"]
    let n ← natField req "n"
    if n = 0 then throw "empty: needs a coordinate"
    let T : Fin n → Taylm 𝕋 n := Taylm.empty n
    pure [("T", aux_array dops T)])
  | "representsa" | "supportFunc" => some (aux_query dops op req)
  | "rangeTrig" | "rangePow" => some (aux_ranges dops op req)
  -- the elementary functions, CORA.cpp's expansion
  | name => (aux_function name).map fun f => do
    checkFields op req ["T"]
    let d ← aux_parse dops (← field req "T")
    match Taylm.elemLagrange aux_pk.1 aux_pk.2 f d.T with
    | some R => pure (aux_print dops R)
    | none => throw s!"{op}: the range of the model leaves the domain of {op}"

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
