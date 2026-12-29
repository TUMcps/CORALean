import CORALean.DiscrDynamics.Road.Operations.ConvertInteractionMatrix
import CORALean.DiscrDynamics.Road.Operations.CreatePathFloat
import CORALean.DiscrDynamics.Road.Operations.DeviationProbabilityFloat
import CORALean.DiscrDynamics.Road.Operations.RectangleIsIntersecting
import CORALean.DiscrDynamics.Road.Operations.Rot2dFloat
import CORALean.DiscrDynamics.Road.Operations.SegCenterFloat
import CORALean.DiscrDynamics.Road.Operations.SegDataFloat
import CORALean.DiscrDynamics.Road.Operations.SegPolytopeFloat
import CORALean.DiscrDynamics.Road.Operations.VehicleBodyFloat
import CORALean.Examples.Oracle.Ops.SetCodec

/-!
# The segments of a lane, paths and rectangles of the occupancy prediction

`road.<name>` with the machine's cosine, sine and `π` rounded to nearest, so dtype `nearest` only.
The theorems of the definitions are `Road.vehicleBodyFloat_mass`,
`Road.deviationProbabilityFloat_mass`, `Road.rot2dFloat_rotates` and their siblings.

A road is its points `(K, 2)`, the headings `(K, 1)`, the width and the number of deviation
segments.

## Inputs
* `dops` – dtype operations
* `name` – name of the operation after the dot
* `req` – request

## Output
* response fields or an error message
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The machine's cosine, sine and `π`. -/
private def aux_trig (dops : DtypeOps 𝕋) (op : String) :
    Except String ((𝕋 → 𝕋) × (𝕋 → 𝕋) × 𝕋) := do
  let some e := (FloatOps.elemOverride : Option (ElemOverride 𝕋))
    | throw s!"{op}: needs the machine's cosine, dtype nearest"
  pure (e.cos, e.sin, ← dops.readExact "pi" (.dy ⟨884279719003555, -48⟩))

/-- The scalar of the field `name`. -/
private def aux_scalar (dops : DtypeOps 𝕋) (req : Json) (name : String) : Except String 𝕋 := do
  dops.readExact name (← scalarField req name)

/-- A natural number as a float. -/
private def aux_nat (dops : DtypeOps 𝕋) (k : ℕ) : Except String 𝕋 :=
  dops.readExact "index" (.dy ⟨k, 0⟩)

/-- The point and the heading of the path point `i`. -/
private def aux_point (dops : DtypeOps 𝕋) (req : Json) (i : ℕ) :
    Except String ((𝕋 × 𝕋) × 𝕋) := do
  let p ← parseMatDyn dops.readExact (← field req "points")
  let a ← parseMatDyn dops.readExact (← field req "angles")
  if h : i < p.r ∧ p.c = 2 ∧ i < a.r ∧ a.c = 1 then
    pure ((p.M ⟨i, h.1⟩ ⟨0, by omega⟩, p.M ⟨i, h.1⟩ ⟨1, by omega⟩),
      a.M ⟨i, h.2.2.1⟩ ⟨0, by omega⟩)
  else throw s!"road: no path point {i}, or points not (K, 2) and angles not (K, 1)"

/-- Rows of pairs as a matrix. -/
private def aux_pairs (dops : DtypeOps 𝕋) (l : List (𝕋 × 𝕋)) : Json :=
  let a := l.toArray
  printMat dops.showExact (r := a.size) (c := 2) fun i j =>
    if j.val = 0 then (a[i]).1 else (a[i]).2

/-- The center, the pose or the corners of one segment. -/
private def aux_segment (dops : DtypeOps 𝕋) (name : String) (req : Json) : Resp := do
  checkFields name req ["points", "angles", "width", "count", "segment", "deviation"]
  let (cos, sin, pi) ← aux_trig dops name
  let width ← aux_scalar dops req "width"
  let count ← natField req "count"
  let i ← natField req "segment"
  let d ← natField req "deviation"
  if count ≤ d then throw s!"{name}: no deviation segment {d}"
  let n ← aux_nat dops count
  let dev ← aux_nat dops d
  let (p₀, a₀) ← aux_point dops req i
  -- the end of the chord: the next point, the last segment being its own end
  let rows ← natField (← field req "points") "rows"
  let last := rows ≤ i + 1
  let (p₁, a₁) ← aux_point dops req (if last then i else i + 1)
  match name with
  | "segCenter" =>
    if last then throw s!"{name}: no segment {i}"
    pure [("P", aux_pairs dops [Road.segCenterFloat cos sin pi width n dev p₀ p₁ a₀ a₁])]
  | "segData" =>
    pure [("P", aux_pairs dops [Road.segDataFloat cos sin pi width n dev p₀ p₁ a₀])]
  | _ =>
    let next ← aux_nat dops (d + 1)
    let corner := fun (e p : 𝕋 × 𝕋 × 𝕋) => Road.segPolytopeFloat cos sin pi width n e.1
      (p.1, p.2.1) p.2.2
    let low := (dev, dev, dev)
    let up := (next, next, next)
    let start := (p₀.1, p₀.2, a₀)
    let stop := (p₁.1, p₁.2, a₁)
    pure [("P", aux_pairs dops
      [corner low start, corner up start, corner low stop, corner up stop])]

/-- The points and headings of a created path. -/
private def aux_createPath (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "createPath" req ["start", "turns", "steps", "length"]
  let (cos, sin, _) ← aux_trig dops "createPath"
  let start ← parseVecFixed dops.readExact 3 (← field req "start")
  let ⟨n, turns⟩ ← parseVecDyn dops.readExact (← field req "turns")
  let L ← aux_scalar dops req "length"
  let steps ← (← arrField req "steps").toList.mapM fun j => j.getNat?
  if steps.length ≠ n then throw "createPath: one number of steps per turn"
  let all := (((List.finRange n).map fun i => turns i).zip steps).flatMap
    fun p => List.replicate p.2 p.1
  let states := Road.createPathFloat cos sin L (start 0, start 1, start 2) all
  let a := states.toArray
  pure [("P", aux_pairs dops (states.map fun s => (s.2.1, s.2.2))),
    ("angles", printMat dops.showExact (r := a.size) (c := 1) fun i _ => (a[i]).1)]

/-- The interaction matrix of the blocks `(Uf·Ul, Nf·Nl)`. -/
private def aux_convert (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "convertInteractionMatrix" req ["blocks", "Uf", "Ul", "Nf", "Nl"]
  let Uf ← natField req "Uf"
  let Ul ← natField req "Ul"
  let Nf ← natField req "Nf"
  let Nl ← natField req "Nl"
  let B ← parseMatDyn dops.readExact (← field req "blocks")
  if h : B.r = Uf * Ul ∧ B.c = Nf * Nl then
    let blocks : Fin Uf → Fin Ul → Fin Nf → Fin Nl → 𝕋 := fun u v i j =>
      B.M (Fin.cast h.1.symm (finProdFinEquiv (u, v)))
        (Fin.cast h.2.symm (finProdFinEquiv (i, j)))
    pure [("P", printMat dops.showExact (Road.convertInteractionMatrix blocks))]
  else throw "convertInteractionMatrix: blocks must be (Uf*Ul, Nf*Nl)"

/-- Whether two rectangles meet. -/
private def aux_rectangle (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "rectangle" req ["a", "b"]
  let (cos, sin, pi) ← aux_trig dops "rectangle"
  let a ← parseVecFixed dops.readExact 5 (← field req "a")
  let b ← parseVecFixed dops.readExact 5 (← field req "b")
  valueBool (Road.rectangleIsIntersecting cos sin pi (a 0, a 1, a 2, a 3, a 4)
    (b 0, b 1, b 2, b 3, b 4))


/-- The probabilities of the new cells. -/
private def aux_vehicleBody (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "vehicleBody" req ["old", "new", "stretch", "p"]
  let ⟨a, old⟩ ← parseVecDyn dops.readExact (← field req "old")
  let ⟨b, new⟩ ← parseVecDyn dops.readExact (← field req "new")
  let stretch ← aux_scalar dops req "stretch"
  let ⟨k, p⟩ ← parseVecDyn dops.readExact (← field req "p")
  if h : a = k + 1 ∧ 0 < b then
    let q := Road.vehicleBodyFloat (N := b - 1) (fun i => old (Fin.cast h.1.symm i))
      (fun j => new (Fin.cast (by omega) j)) stretch (fun i => p i)
    pure [("P", printMat dops.showExact (r := b - 1) (c := 1) fun j _ => q j)]
  else throw "vehicleBody: one old divider more than probabilities, and new dividers"


/-- The probabilities of a lane change, one row per time step. -/
private def aux_deviation (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "deviationProbability" req ["std", "field", "body", "lc"]
  let std ← parseVecFixed dops.readExact 9 (← field req "std")
  let cells ← parseVecFixed dops.readExact 17 (← field req "field")
  let body ← parseVecFixed dops.readExact 15 (← field req "body")
  let L ← parseMatDyn dops.readExact (← field req "lc")
  if h : L.c = 11 then
    let q := fun t => Road.deviationProbabilityFloat (fun k => std k) (fun k => cells k)
      (fun k => body k) fun i => L.M t (Fin.cast h.symm i)
    -- one row per time step
    pure [("P", printMat dops.showExact (r := L.r) (c := 16) fun t k => (q t).1 k),
      ("shown", printMat dops.showExact (r := L.r) (c := 14) fun t k => (q t).2 k)]
  else throw "deviationProbability: one probability per state, 11 states"


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `road.<name>`, run; `none` for a name this file does not serve. -/
@[noinline, nospecialize]
def handleRoadOp (dops : DtypeOps 𝕋) (name : String) (req : Json) : Option Resp :=
  match name with
  | "segCenter" => some (aux_segment dops name req)
  | "segData" => some (aux_segment dops name req)
  | "segPolytope" => some (aux_segment dops name req)
  | "createPath" => some (aux_createPath dops req)
  | "convertInteractionMatrix" => some (aux_convert dops req)
  | "rectangle" => some (aux_rectangle dops req)
  | "vehicleBody" => some (aux_vehicleBody dops req)
  | "deviationProbability" => some (aux_deviation dops req)
  -- the turn of points, inline
  | "rot2d" => some (do
      checkFields name req ["theta", "points"]
      let (cos, sin, _) ← aux_trig dops name
      let θ ← aux_scalar dops req "theta"
      let P ← parseMatDyn dops.readExact (← field req "points")
      if h : P.r = 2 then
        let q := fun k => Road.rot2dFloat cos sin θ (P.M ⟨0, by omega⟩ k) (P.M ⟨1, by omega⟩ k)
        pure [("P", printMat dops.showExact (r := 2) (c := P.c) fun i k =>
          if i.val = 0 then (q k).1 else (q k).2)]
      else throw "rot2d: the points must be (2, K)")
  | _ => none

/-- Every op of this file, without the `road.` prefix. -/
def roadOpNames : List String :=
  [ "convertInteractionMatrix", "createPath", "deviationProbability", "rectangle", "rot2d",
    "segCenter", "segData", "segPolytope", "vehicleBody" ]

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
