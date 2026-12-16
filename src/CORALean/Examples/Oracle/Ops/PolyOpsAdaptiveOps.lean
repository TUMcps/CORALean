import CORALean.ContDynamics.NonlinearSys.Operations.PolyOpsAdaptiveFloat
import CORALean.Examples.Oracle.Ops.OpCommon
import CORALean.Examples.Oracle.Ops.PolyZonotopeHash

/-!
# `nonlinearSys.polyOps`: CORA.cpp's reductions and sums of polynomial zonotopes

`NonlinearSys.polyOpsAdaptiveFloat` on one operation `fn` of `priv_poly_ops`: `reduceAdaptive` (`P`,
`diagpercent`), `reduceOnlyDep` (`P`, `order`), `plus` (`P`, `Q`), `plusZonotope` (`P`, `Zc`,
`ZG`), `exactPlus` and `linComb` (`P`, `Q`), `intervalMap` (`lo`, `hi`, `P`), `restructure` (`P`),
`absorbIndependent` (`P`, `above`), `radius` (`P`) and `volumeRatioExceeds` (`P`, `ratio`). A set
is `{"c", "G", "GI", "E", "id"}`, the generators one per row as `{"rows", "cols", "data"}`, `E`
the exponents of each dependent generator. A scalar is `"m*2^e"`, `null` for NaN, `"inf"` or
`"-inf"`. At `nearest` only: the reductions branch on rounded values.

## Inputs
* `dops` – dtype operations
* `req` – request

## Output
* the response fields, or an error message
-/

-- Authors:       Claude Opus 5.5
-- Written:       16-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float FloatOps
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- Newton steps of a square root (unused at `nearest`). -/
private def aux_p : ℕ := 60

/-- A scalar of the wire: `null` is NaN, `"inf"` and `"-inf"` the infinities. -/
private def aux_readScalar (dops : DtypeOps 𝕋) (name : String) (j : Json) : Except String 𝕋 :=
  match j with
  | Json.null => pure (divUp zero zero)
  | Json.str "inf" => pure (divUp one zero)
  | Json.str "-inf" => pure (neg (divUp one zero))
  | _ => do dops.readExact name (← scalarField (Json.mkObj [(name, j)]) name)

/-- A scalar for the wire. -/
private def aux_showScalar (dops : DtypeOps 𝕋) (x : 𝕋) : Json :=
  let inf : 𝕋 := divUp one zero
  if ToRat.isNaN x then Json.null
  else if le inf x then Json.str "inf"
  else if le x (neg inf) then Json.str "-inf"
  else Json.str (dops.showExact x)

/-- A list of scalars of the wire. -/
private def aux_readScalars (dops : DtypeOps 𝕋) (name : String) (j : Json) :
    Except String (Array 𝕋) := do
  match j.getArr? with
  | .ok a => a.mapM (aux_readScalar dops name)
  | .error _ => throw s!"`{name}` must be an array"

/-- Scalars for the wire. -/
private def aux_showScalars (dops : DtypeOps 𝕋) (xs : Array 𝕋) : Json :=
  Json.arr (xs.map (aux_showScalar dops))

/-- The rows of a matrix of the wire, `{"rows", "cols", "data"}`. -/
private def aux_readRows (dops : DtypeOps 𝕋) (name : String) (j : Json) :
    Except String (Array (Array 𝕋)) := do
  let r ← natField j "rows"
  let c ← natField j "cols"
  let d ← aux_readScalars dops name (← field j "data")
  if d.size ≠ r * c then throw s!"`{name}`: {r} rows and {c} columns need {r * c} entries"
  pure ((Array.range r).map fun i => d.extract (i * c) (i * c + c))

/-- The rows of a matrix with `c` columns for the wire. -/
private def aux_showRows (dops : DtypeOps 𝕋) (c : ℕ) (M : Array (Array 𝕋)) : Json :=
  Json.mkObj [("rows", Lean.toJson M.size), ("cols", Lean.toJson c),
    ("data", aux_showScalars dops M.flatten)]

/-- A list of natural numbers of the wire. -/
private def aux_readNats (name : String) (j : Json) : Except String (Array ℕ) :=
  match j.getArr? with
  | .ok a => a.mapM fun x => match x.getNat? with
    | .ok k => pure k
    | .error _ => throw s!"`{name}` must hold natural numbers"
  | .error _ => throw s!"`{name}` must be an array"

/-- A set of the wire, its generators of the dimension of its center. -/
private def aux_readSet (dops : DtypeOps 𝕋) (name : String) (j : Json) :
    Except String (NonlinearSys.PolyRaw 𝕋) := do
  let c ← aux_readScalars dops name (← field j "c")
  let G ← aux_readRows dops name (← field j "G")
  let GI ← aux_readRows dops name (← field j "GI")
  let E ← match (← field j "E").getArr? with
    | .ok a => a.mapM (aux_readNats name)
    | .error _ => throw s!"`{name}.E` must be an array"
  let id ← aux_readNats name (← field j "id")
  if (G ++ GI).any (·.size ≠ c.size) then throw s!"`{name}`: a generator of the wrong dimension"
  if E.size ≠ G.size || E.any (·.size ≠ id.size) then
    throw s!"`{name}`: one exponent per factor of each dependent generator"
  pure ⟨c, G, GI, E, id⟩

/-- A set for the wire. -/
private def aux_showSet (dops : DtypeOps 𝕋) (Z : NonlinearSys.PolyRaw 𝕋) : Json :=
  Json.mkObj [("c", aux_showScalars dops Z.c), ("G", aux_showRows dops Z.c.size Z.G),
    ("GI", aux_showRows dops Z.c.size Z.GI),
    ("E", Json.arr (Z.E.map fun col => Json.arr (col.map Lean.toJson))),
    ("id", Json.arr (Z.id.map Lean.toJson))]

/-- The call of the request. -/
private def aux_readCall (dops : DtypeOps 𝕋) (req : Json) :
    Except String (NonlinearSys.PolyOpsCall 𝕋) := do
  let P ← aux_readSet dops "P" (← field req "P")
  let Q := fun _ : Unit => do aux_readSet dops "Q" (← field req "Q")
  let same := fun (Q : NonlinearSys.PolyRaw 𝕋) =>
    if Q.c.size = P.c.size then pure Q else throw "polyOps: the sets differ in dimension"
  match (← field req "fn").getStr? with
  | .ok "reduceAdaptive" =>
    pure (.reduceAdaptive P (← aux_readScalar dops "diagpercent" (← field req "diagpercent")))
  | .ok "reduceOnlyDep" => pure (.reduceOnlyDep P (← natField req "order"))
  | .ok "plus" => pure (.plus P (← same (← Q ())))
  | .ok "plusZonotope" =>
    let c ← aux_readScalars dops "Zc" (← field req "Zc")
    let G ← aux_readRows dops "ZG" (← field req "ZG")
    if c.size ≠ P.c.size || G.any (·.size ≠ P.c.size) then
      throw "polyOps: the zonotope differs in dimension"
    pure (.plusZonotope P c G)
  -- the sums, the hull and the map
  | .ok "exactPlus" => pure (.exactPlus P (← same (← Q ())))
  | .ok "linComb" => pure (.linComb P (← same (← Q ())))
  | .ok "intervalMap" =>
    let lo ← aux_readRows dops "lo" (← field req "lo")
    let hi ← aux_readRows dops "hi" (← field req "hi")
    if lo.size ≠ hi.size || (lo ++ hi).any (·.size ≠ P.c.size) then
      throw "polyOps: the bounds of the matrix must be (m, n)"
    pure (.intervalMap lo hi P)
  | .ok "restructure" => pure (.restructure P)
  | .ok "absorbIndependent" => pure (.absorbIndependent P (← natField req "above"))
  | .ok "radius" => pure (.radius P)
  | .ok "volumeRatioExceeds" =>
    pure (.volumeRatioExceeds P (← aux_readScalar dops "ratio" (← field req "ratio")))
  | _ => throw "polyOps: unknown `fn`"


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `nonlinearSys.polyOps`: one operation of `priv_poly_ops`. -/
@[noinline, nospecialize]
def handlePolyOpsAdaptive (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "polyOps" req
    ["fn", "P", "Q", "diagpercent", "order", "Zc", "ZG", "lo", "hi", "above", "ratio"]
  if dops.guaranteed then
    throw s!"polyOps: not served at the guaranteed dtype `{dops.label}`: the reductions branch \
      on rounded values; use dtype `nearest`"
  let call ← aux_readCall dops req
  match NonlinearSys.polyOpsAdaptiveFloat aux_p (hashedColumnOrder #[]) call with
  | .set Z => pure [("P", aux_showSet dops Z)]
  | .vec v => pure [("value", aux_showScalars dops v)]
  | .bool b => pure [("value", Json.bool b)]

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
