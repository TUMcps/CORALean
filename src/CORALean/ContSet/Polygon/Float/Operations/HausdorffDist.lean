module

public import CORALean.ContSet.Interval.Float.Operations.Magnitude
public import CORALean.ContSet.Polygon.Float.Operations.PieceHolds
public import CORALean.ContSet.Polygon.Float.Polygon
public import CORALean.ContSet.VPolytope.Float.Operations.Materialise
public import CORALean.Global.Float.Sqrt

@[expose] public section

/-!
# `Polygon.hausdorffDist`, over a floating-point scalar

An upper bound of the Hausdorff distance of two polygons, each a union of convex pieces. The
largest distance of a vertex to the other polygon is none where that polygon is not convex
(`Real.Polygon.hausdorffDistVerticesCora_counterexample`). The distance to a convex piece `q` is
convex, so a convex cell `c` with vertices `v` is within `min_q max_v d(v, q)` of the polygon, and
no closer than `max_v min_q d(v, q)`.

Where the two differ by more than `tol`, `c` is cut in two at the middle of its longest diagonal,
which replaces one of its ends in each half. After `fuel` cells the bounds of those left count.

## Inputs
* `tol` – width of the bounds at which a cell is not cut any more
* `fuel` – number of cells at most, for each direction
* `P` – polygon
* `Q` – polygon

## Output
* an upper bound of the distance; none if one polygon has no piece and the other has one
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The least of the values that are there. -/
@[step_of Polygon.hausdorffDist]
def Polygon.step_hausdorffMin : List (Option 𝕋) → Option 𝕋
  | [] => none
  | none :: l => step_hausdorffMin l
  | some a :: l => match step_hausdorffMin l with
    | none => some a
    | some b => some (minimum a b)

/-- The largest of the values and `0`, none if one is not there. -/
@[step_of Polygon.hausdorffDist]
def Polygon.step_hausdorffMax : List (Option 𝕋) → Option 𝕋
  | [] => some zero
  | o :: l => o.bind fun a => (step_hausdorffMax l).map (maximum a)

/-- The distance of `x` to the point of the segment from `a` to `b` nearest to it, rounded up. -/
@[step_of Polygon.hausdorffDist]
def Polygon.step_hausdorffSegment (x a b : Vec 𝕋 2) : 𝕋 :=
  -- the nearest point `a + t (b - a)`, `t` in `[0, 1]`
  let d : Fin 2 → 𝕋 := fun i => subDown (b i) (a i)
  let num := addDown (mulDown (subDown (x 0) (a 0)) (d 0)) (mulDown (subDown (x 1) (a 1)) (d 1))
  let den := addUp (mulUp (d 0) (d 0)) (mulUp (d 1) (d 1))
  let t := if ltStrict zero den then minimum one (maximum zero (divDown num den)) else zero
  -- the difference to it, bounded on both sides
  let D : Interval (Vec 𝕋 2) :=
    ⟨fun i => subDown (x i) (addUp (a i) (mulUp t (subUp (b i) (a i)))),
      fun i => subUp (x i) (addDown (a i) (mulDown t (d i)))⟩
  normUp 64 D.materialise.magnitude

/-- The distance of `x` to the hull of the vertices of `q`, rounded up: `0` inside, else the least
to a segment between two vertices. -/
@[step_of Polygon.hausdorffDist]
def Polygon.step_hausdorffPoint (q : VPolytope (Vec 𝕋 2)) (x : Vec 𝕋 2) : Option 𝕋 :=
  if Polygon.pieceHolds q x then some zero else
    Polygon.step_hausdorffMin ((List.finRange q.k).flatMap fun a : Fin q.k =>
      ((List.finRange q.k).drop a.val).map fun b =>
        some (Polygon.step_hausdorffSegment x (q.V a) (q.V b)))

/-- The bounds of the distance of a cell to the pieces `Q`: the largest over its vertices of the
distance to `Q`, a guide only, and an upper bound for the whole cell. -/
@[step_of Polygon.hausdorffDist]
def Polygon.step_hausdorffBounds (Q : List (VPolytope (Vec 𝕋 2))) (c : VPolytope (Vec 𝕋 2)) :
    Option (𝕋 × 𝕋) :=
  let rows := Q.map fun q => (List.finRange c.k).map fun v =>        -- d(v, q)
    Polygon.step_hausdorffPoint q (c.V v)
  let low := Polygon.step_hausdorffMax ((List.finRange c.k).map fun v =>
    Polygon.step_hausdorffMin (rows.map fun row => row[v.val]?.join)) -- max_v min_q
  let high := Polygon.step_hausdorffMin (rows.map Polygon.step_hausdorffMax) -- min_q max_v
  low.bind fun l => high.map fun r => (l, addUp r (normUp 64 c.I_error.magnitude))

/-- The ends of the longest diagonal of a cell. -/
@[step_of Polygon.hausdorffDist]
def Polygon.step_hausdorffDiagonal (c : VPolytope (Vec 𝕋 2)) : Option (Fin c.k × Fin c.k) :=
  let length := fun (a b : Fin c.k) =>
    let d : Fin 2 → 𝕋 := fun i => subDown (c.V b i) (c.V a i)
    addUp (mulUp (d 0) (d 0)) (mulUp (d 1) (d 1))
  ((List.finRange c.k).flatMap fun a : Fin c.k =>
    ((List.finRange c.k).drop (a.val + 1)).map fun b =>
    ((a, b), length a b)).foldl (fun best p => match best with
      | none => some p
      | some q => if ltStrict q.2 p.2 then some p else some q) none |>.map Prod.fst

/-- The cell with the vertex `b` replaced by the middle of `a` and `b`, its rounding in the box. -/
@[step_of Polygon.hausdorffDist]
def Polygon.step_hausdorffHalf (c : VPolytope (Vec 𝕋 2)) (a b : Fin c.k) : VPolytope (Vec 𝕋 2) :=
  let m : Vec 𝕋 2 := fun i => half (addDown (c.V a i) (c.V b i))
  let gap : Vec 𝕋 2 := fun i => subUp (half (addUp (c.V a i) (c.V b i))) (m i)
  VPolytope.materialise
    ⟨c.k, Function.update c.V b m, ⟨c.I_error.inf, fun i => addUp (c.I_error.sup i) (gap i)⟩⟩

/-- The cells `cs` in order, cut where their bounds are apart; `low` and `high` are the largest
bounds so far. -/
@[step_of Polygon.hausdorffDist]
def Polygon.step_hausdorffLoop (tol : 𝕋) (Q : List (VPolytope (Vec 𝕋 2))) :
    ℕ → List (VPolytope (Vec 𝕋 2)) → 𝕋 → 𝕋 → Option 𝕋
  | _, [], _, high => some high
  | 0, cs, _, high => (Polygon.step_hausdorffMax (cs.map fun c =>    -- no cuts are left
      (Polygon.step_hausdorffBounds Q c).map Prod.snd)).map (maximum high)
  | f + 1, c :: cs, low, high => (Polygon.step_hausdorffBounds Q c).bind fun b =>
      let low' := maximum low b.1
      if le b.2 (addUp low' tol) then step_hausdorffLoop tol Q f cs low' (maximum high b.2) else
      match Polygon.step_hausdorffDiagonal c with
      | none => step_hausdorffLoop tol Q f cs low' (maximum high b.2)          -- a point
      | some (i, j) => if i = j then step_hausdorffLoop tol Q f cs low' (maximum high b.2) else
        step_hausdorffLoop tol Q f
          (cs ++ [Polygon.step_hausdorffHalf c i j, Polygon.step_hausdorffHalf c j i]) low' high


-- =====================================  MAIN DEFINITION  ====================================== --

/-- An upper bound of the Hausdorff distance of `P` and `Q`. -/
def Polygon.hausdorffDist (tol : 𝕋) (fuel : ℕ) (P Q : Polygon 𝕋) : Option 𝕋 :=
  -- the pieces whose box holds the origin, so that their hull is in the polygon
  let hulls := fun R : Polygon 𝕋 => R.sets.filter fun p => (List.finRange 2).all fun i =>
    le (p.I_error.inf i) zero && le zero (p.I_error.sup i)
  -- one direction, then the other
  (Polygon.step_hausdorffLoop tol (hulls Q) fuel P.sets zero zero).bind fun a =>
    (Polygon.step_hausdorffLoop tol (hulls P) fuel Q.sets zero zero).map fun b => maximum a b

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
