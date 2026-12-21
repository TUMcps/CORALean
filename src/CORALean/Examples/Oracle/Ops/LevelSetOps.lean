import CORALean.ContSet.LevelSet.Float.Operations.IntersectFloat
import CORALean.ContSet.PolyZonotope.Float.Operations.Construct
import CORALean.Examples.Oracle.Ops.OpCommon
import CORALean.Examples.Oracle.Ops.PolyZonotopeCodec
import CORALean.Examples.Oracle.Ops.PolyZonotopeHash

/-!
# `levelSet.intersect`: CORA.cpp's intersection of a level set and a polynomial zonotope

`LevelSet.intersectFloat`, CORA.cpp's `LevelSet::intersect` in its order at nearest, the values of
the level set's function given: `n`, `point` (the set has no extent), `c0`, `gens` (its center and
dependent generators, a row each), `g` (`f` at its point), `tol`; `lo`, `hi` (the box contracted to
the level set, left out if empty), `f`, `grad`, `hess` at the box's center and `third_lo`,
`third_hi` (the third derivatives over the box, row `k n + a`, column `b`). The reply: `empty`,
`box` (then `lo`, `hi`), else the set `c`, `G`, `GI` (a row per generator) and `E` (an exponent
vector per dependent generator) after CORA.cpp's constructor.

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

/-- A matrix of the request with `c` columns, as its rows. -/
private def aux_rows (dops : DtypeOps 𝕋) (req : Json) (name : String) (c : Nat) :
    Except String (List (Vec 𝕋 c)) := do
  let d ← parseMatDyn dops.readExact (← field req name)
  if d.r ≠ 0 ∧ d.c ≠ c then throw s!"levelSet.intersect: `{name}` has {d.c} columns, not {c}"
  pure (List.ofFn fun i : Fin d.r => fun j : Fin c =>
    if h : j.val < d.c then d.M i ⟨j.val, h⟩ else zero)

/-- A scalar of the request. -/
private def aux_scalar (dops : DtypeOps 𝕋) (req : Json) (name : String) : Except String 𝕋 := do
  dops.readExact name (← scalarField req name)

/-- A list of vectors for the wire, a row each. -/
private def aux_printRows (dops : DtypeOps 𝕋) {n h : Nat} (G : Fin h → Vec 𝕋 n) : Json :=
  printMat dops.showExact (r := h) (c := n) fun i j => G i j


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `levelSet.intersect`: `LevelSet.intersectFloat`. -/
def handleLevelSetIntersect (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  dops.requireUnguaranteed "levelSet.intersect"
  checkFields "intersect" req ["n", "point", "c0", "gens", "g", "tol", "lo", "hi", "f", "grad",
    "hess", "third_lo", "third_hi"]
  -- the set: its point and its generators
  let n ← natField req "n"
  let point ← match (← field req "point").getBool? with
    | .ok b => pure b
    | .error _ => throw "levelSet.intersect: `point` must be a boolean"
  let c0 ← parseVecFixed dops.readExact n (← field req "c0")
  let gens ← aux_rows dops req "gens" n
  -- the box and the derivatives at its center
  let box ← match fieldOpt req "lo", fieldOpt req "hi" with
    | some l, some u => pure (some (← parseVecFixed dops.readExact n l,
        ← parseVecFixed dops.readExact n u))
    | _, _ => pure none
  let grad ← parseVecFixed dops.readExact n (← field req "grad")
  let hess ← aux_rows dops req "hess" n
  let tLo ← aux_rows dops req "third_lo" n
  let tHi ← aux_rows dops req "third_hi" n
  let zeroV : Vec 𝕋 n := fun _ => zero
  let third (k a b : Fin n) : 𝕋 × 𝕋 :=
    ((tLo.getD (k.val * n + a.val) zeroV) b, (tHi.getD (k.val * n + a.val) zeroV) b)
  let R := LevelSet.intersectFloat point c0 gens (← aux_scalar dops req "g")
    (← aux_scalar dops req "tol") box (← aux_scalar dops req "f") grad
    (fun i j => (hess.getD i.val zeroV) j) third
  -- the result: empty, the box or the set
  match R with
  | none => pure [("empty", Json.bool true), ("box", Json.bool false)]
  | some (.inl (l, u)) =>
    pure [("empty", Json.bool false), ("box", Json.bool true), ("lo", printVec dops.showExact l),
      ("hi", printVec dops.showExact u)]
  | some (.inr P₀) =>
    -- CORA.cpp's constructor: zero generators dropped, equal exponents added
    let P := PolyZonotope.nonzeroIndepGens (P₀.construct (hashedColumnOrder #[]))
    pure [("empty", Json.bool false), ("box", Json.bool false), ("c", printVec dops.showExact P.c),
      ("G", aux_printRows dops P.G), ("GI", aux_printRows dops P.GI),
      ("E", Json.arr (Array.ofFn fun l : Fin P.h =>
        Json.arr (Array.ofFn fun k : Fin P.p => Lean.toJson (P.E k l))))]

/-- Every op of `levelSet.`, without the prefix. -/
def levelSetOpNames : List String := [ "intersect" ]

/-- `op` of `levelSet.`, run; `none` for a name this file does not serve. -/
@[noinline, nospecialize]
def handleLevelSetOp (dops : DtypeOps 𝕋) (op : String) (req : Json) : Option Resp :=
  match op with
  | "intersect" => some (handleLevelSetIntersect dops req)
  | _ => none

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
