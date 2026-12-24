module

public import CORALean.ContSet.ConZonotope.Float.Operations.FourierMotzkinPasses
public import CORALean.ContSet.Zonotope.Float.Operations.Materialise
public import CORALean.Global.StepOf
public import CORALean.NN.Definitions.SetBasedNetBounding
public import CORALean.NN.Definitions.SetBasedNetEnclosures
public import CORALean.NN.Definitions.VerifyOptionsFloat
public import CORALean.NN.Definitions.VerifyRunFloat
public import CORALean.NN.Operations.SetBasedNetCenterBox
public import CORALean.NN.Operations.SetBasedNetCheckPoints
public import CORALean.NN.Operations.SetBasedNetExcluded
public import CORALean.NN.Operations.SetBasedNetOuterCenter
public import CORALean.NN.Operations.SetBasedNetRowLowerBounds
public import CORALean.NN.Operations.VerifyOptionsCut
public import CORALean.NN.Operations.ZonotopeOfRadii

@[expose] public section

/-!
# `SetBasedNet.verify` over floats, in CORA.cpp's order

[1, Alg. 1] as CORA.cpp's `ConZonotopeBounding` and `verify.cpp` run it at the bounding
`"conzonotope"`, operation by operation: a queue of boxes in batches, per set the check (8) on
the network's zonotope, the vertices (9) confirmed through `Φ` at binary32 points, the splits of `E`
cut into pieces, each refined by [1, Prop. 2] with [1, Prop. 3] in either order of its sums; the
attack `"zonotack"` around the loop. `VERIFIED` is sound at every sound dtype and any splits
(`SetBasedNet.verify_verified`): (8) is rounded down, `enclose`'s error box read, centers, radii and
rescaling rounded outward; the rows keep the input factors, a point child stays queued. At
round-to-nearest the rounding terms are zero and the run is CORA.cpp's, bit for bit.

## Inputs
* `E` – the network's output zonotopes and the input generators, in the check and for open sets,
  with the rows on an open set's factors and its splits
* `bounding` – the lower bounds and the excluded polytopes of a batch (CORA.cpp's bounding method)
* `Φ` – the network's function
* `round32` – the roundings to binary32
* `lo` – lower ends of the boxes, one per case
* `hi` – upper ends of the boxes
* `A` – rows of the unsafe polytopes, `P` polytopes of `K` rows
* `b` – offsets of the rows
* `pc` – the case of each polytope
* `o` – the options

## Output
* the verdict, the batches and the counts of the run

## References

* [1] [L. Koller, T. Ladner and M. Althoff. "Out of the Shadows: Exploring a Latent Space for Neural
      Network Verification". Proceedings of the International Conference on Learning
      Representations, 2026.](../../../../references/2026/koller-iclr-latent-space.md)
-/

-- Authors:       Claude Opus 5.5, Claude Opus 5.6, Claude Sonnet 5.6
-- Written:       03-December-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n k P K : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- `-1`, `0` or `1`: the sign of `a`, `0` at zero. -/
@[step_of SetBasedNet.verify]
def SetBasedNet.step_sign (a : 𝕋) : 𝕋 :=
  if ltStrict zero a then one else if ltStrict a zero then neg one else zero

/-- Whether `a` and `b` are equal. -/
@[step_of SetBasedNet.verify]
def SetBasedNet.step_eq (a b : 𝕋) : Bool := le a b && le b a

/-- Generator `g` of `Y`, zero beyond its generators. -/
@[step_of SetBasedNet.verify]
def SetBasedNet.step_gen (Y : Zonotope (Vec 𝕋 k)) (g : ℕ) : Vec 𝕋 k :=
  if h : g < Y.h then Y.G ⟨g, h⟩ else fun _ => zero

/-- The vertices (9) of a box's open polytopes, row by row: `c_x - Σ_g sign(A_k G_y,g) G_x,g` over
the generators `g` of the input set `X`, each with the case `c`. -/
@[step_of SetBasedNet.verify]
def SetBasedNet.step_vertices (A : Fin P → Mat 𝕋 K k) (X : Zonotope (Vec 𝕋 n)) (c : ℕ)
    (Y : Zonotope (Vec 𝕋 k)) (excl : List Bool) : List (Vector 𝕋 n × ℕ) :=
  (List.finRange P).flatMap fun p =>
    if excl.getD p.val true then [] else (List.finRange K).map fun row =>
      let s : Vector 𝕋 X.h := Vector.ofFn fun g =>
        neg (SetBasedNet.step_sign (dotUp (SetBasedNet.step_gen Y g.val) (A p row)))
      (Vector.ofFn fun j => addUp (X.c j)
        (sumUp fun g : Fin X.h => mulUp (s.get g) (X.G g j)), c)

/-- The rows of the two sides of a split's neuron, at most zero first; none for a linear form. -/
@[step_of SetBasedNet.verify]
def SetBasedNet.step_sides (sideRow : SetBasedNet.Side → Array 𝕋 × 𝕋) :
    SetBasedNet.Split 𝕋 → (Array 𝕋 × 𝕋) × (Array 𝕋 × 𝕋)
  | .form _ _ => ((#[], zero), (#[], zero))
  | .neuron l i => (sideRow (l, i, false), sideRow (l, i, true))

/-- The rows of the pieces `t` of the splits `S`, of `m` pieces each: per form its lower row
`-a β ≤ -cut` and its upper row `a β ≤ cut`, zero where the piece is the first or the last; per
neuron the row of its side, at most zero for the first piece. -/
@[step_of SetBasedNet.verify]
def SetBasedNet.step_pieceRows (m : ℕ)
    (S : List (SetBasedNet.Split 𝕋 × (Array 𝕋 × 𝕋) × (Array 𝕋 × 𝕋))) (t : List ℕ) :
    List (Array 𝕋 × 𝕋) :=
  (S.zip t).flatMap fun
    | ((.form row cuts, _), i) =>
      [if i = 0 then (#[], zero) else (row.map neg, neg (cuts.getD (i - 1) zero)),
        if i + 1 = m then (#[], zero) else (row, cuts.getD i zero)]
    | ((.neuron _ _, le, ge), i) =>
      [if i = 0 then (#[], zero) else ge, if i = 0 ∧ m ≠ 1 then le else (#[], zero)]

/-- The sides that the pieces `t` of the neuron splits remember. -/
@[step_of SetBasedNet.verify]
def SetBasedNet.step_pieceSides (m : ℕ) (splits : List (SetBasedNet.Split 𝕋)) (t : List ℕ) :
    List SetBasedNet.Side :=
  (splits.zip t).filterMap fun
    | (.form _ _, _) => none
    | (.neuron l i, j) => if j ≠ 0 then some (l, i, true) else
        if m ≠ 1 then some (l, i, false) else none

/-- Combination `h` of `s` splits into `m` pieces each, the last split fastest. -/
@[step_of SetBasedNet.verify]
def SetBasedNet.step_digits (m s h : ℕ) : List ℕ :=
  ((List.range s).foldl (fun (acc, rest) _ => ((rest % m) :: acc, rest / m)) ([], h)).1

/-- The rows of polytope `p` above a child's rows `C β ≤ d` for [1, Prop. 3]: its unsafe outputs
`A_k G_y β ≤ b_k - A_k c_y + margin`, the offsets raised by the error box and the rounding of
`A_k G_y`, then `C` and `d`. -/
@[step_of SetBasedNet.verify]
def SetBasedNet.step_polyRows (o : SetBasedNet.VerifyOptions 𝕋) (A : Fin P → Mat 𝕋 K k)
    (b : Fin P → Vec 𝕋 K) (Y : Zonotope (Vec 𝕋 k)) (C : Array (Array 𝕋)) (d : Array 𝕋)
    (p : Fin P) : Mat 𝕋 (K + C.size) Y.h × Vec 𝕋 (K + C.size) :=
  let rowsA : Array (Array 𝕋) :=
    Array.ofFn fun r : Fin K => Array.ofFn fun g : Fin Y.h => dotUp (A p r) (Y.G g)
  let rows := rowsA ++ C
  let dA : Array 𝕋 := Array.ofFn fun r : Fin K =>
    let off := addUp (subUp (b p r) (dotDown (A p r) Y.c)) o.margin
    addUp (addUp off (SetBasedNet.errorBound Y.I_error (A p r)))
      (sumUp fun g : Fin Y.h => subUp (dotUp (A p r) (Y.G g)) (dotDown (A p r) (Y.G g)))
  let offs := dA ++ d
  (fun i g => (rows.getD i.val #[]).getD g.val zero, fun i => offs.getD i.val zero)

/-- The factor box of polytope `p` on a child: the passes of [1, Prop. 3] on its rows,
`none` when crossed. -/
@[step_of SetBasedNet.verify]
def SetBasedNet.step_polyBox (o : SetBasedNet.VerifyOptions 𝕋) (A : Fin P → Mat 𝕋 K k)
    (b : Fin P → Vec 𝕋 K) (Y : Zonotope (Vec 𝕋 k)) (C : Array (Array 𝕋)) (d : Array 𝕋)
    (p : Fin P) : Option (Vector 𝕋 Y.h × Vector 𝕋 Y.h) :=
  let MO := SetBasedNet.step_polyRows o A b Y C d p
  let I := ConZonotope.fourierMotzkinPasses o.cut MO.1 MO.2 o.passes
  let J : Vector 𝕋 Y.h × Vector 𝕋 Y.h := (Vector.ofFn I.inf, Vector.ofFn I.sup)
  if (List.finRange Y.h).any fun g => ltStrict (J.2.get g) (J.1.get g) then none else some J

/-- The factor box of a child: the hull of the boxes of the polytopes of `members` not crossed;
`none` when all are. -/
@[step_of SetBasedNet.verify]
def SetBasedNet.step_bounds (o : SetBasedNet.VerifyOptions 𝕋) (A : Fin P → Mat 𝕋 K k)
    (b : Fin P → Vec 𝕋 K) (Y : Zonotope (Vec 𝕋 k)) (C : Array (Array 𝕋)) (d : Array 𝕋)
    (members : List (Fin P)) : Option (Vector 𝕋 Y.h × Vector 𝕋 Y.h) :=
  let boxes := members.filterMap (SetBasedNet.step_polyBox o A b Y C d)
  match boxes with
  | [] => none
  | _ => some (Vector.ofFn fun g => (SetBasedNet.least (boxes.map (·.1.get g))).getD zero,
      Vector.ofFn fun g => (SetBasedNet.largest (boxes.map (·.2.get g))).getD zero)

/-- One pass of [1, Prop. 2] to the factor box `[bl, bu]`: the input set `(cx, Gx)` rescaled, its
error radii `s`, the rows `C β ≤ d` shifted over all factors and kept on the input ones (the others'
share in `d`), and whether the box did not move (by at most `minMove`). -/
@[step_of SetBasedNet.verify]
def SetBasedNet.step_rescale (o : SetBasedNet.VerifyOptions 𝕋) (cx : Vector 𝕋 n)
    {q : ℕ} (Gx : Vector (Vector 𝕋 n) q) (s : Vector 𝕋 n) (C : Array (Array 𝕋)) (d : Array 𝕋)
    (Y : Zonotope (Vec 𝕋 k)) (bl bu : Vector 𝕋 Y.h) :
    Vector 𝕋 n × Vector (Vector 𝕋 n) q × Vector 𝕋 n × Array (Array 𝕋) × Array 𝕋 × Bool :=
  let (bc, br) := SetBasedNet.centerBox bl bu
  let ix (v : Vector 𝕋 Y.h) (g : ℕ) : 𝕋 := if h : g < Y.h then v.get ⟨g, h⟩ else zero
  -- the input set rescaled to the box, `c_x + G_x β_c`, `G_x Diag(β_r)`, and its rounding
  let cx' : Vector 𝕋 n := Vector.ofFn fun j =>
    addUp (cx.get j) (sumUp fun g : Fin q => mulUp (ix bc g.val) ((Gx.get g).get j))
  let Gx' : Vector (Vector 𝕋 n) q :=
    Vector.ofFn fun g => (Gx.get g).map fun v => mulUp v (ix br g.val)
  let s' : Vector 𝕋 n := Vector.ofFn fun j =>
    addUp (addUp (s.get j) (subUp (cx'.get j) (addDown (cx.get j)
        (sumDown fun g : Fin q => mulDown (ix bc g.val) ((Gx.get g).get j)))))
      (sumUp fun g : Fin q => subUp (mulUp ((Gx.get g).get j) (ix br g.val))
        (mulDown ((Gx.get g).get j) (ix br g.val)))
  -- the rows to the new box over all factors, `d - C β_c`, `C Diag(β_r)`, and their rounding
  let d' : Array 𝕋 := (C.zip d).map fun (row, e) =>
    let off := subUp e (sumDown fun g : Fin Y.h => mulDown (row.getD g.val zero) (ix bc g.val))
    addUp off (sumUp fun g : Fin Y.h =>
      subUp (mulUp (row.getD g.val zero) (ix br g.val))
        (mulDown (row.getD g.val zero) (ix br g.val)))
  let C' : Array (Array 𝕋) := C.map fun row => row.mapIdx fun g v => mulUp v (ix br g)
  -- the stale factors dropped on every pass, their share moved into the offsets
  let d'' : Array 𝕋 := if q < Y.h then (C'.zip d').map fun (row, e) =>
      addUp e (sumUp fun g : Fin (Y.h - q) => absolute (row.getD (q + g.val) zero)) else d'
  let C'' : Array (Array 𝕋) := C'.map fun row => row.mapIdx fun g v => if g < q then v else zero
  let still := (List.range q).all fun g =>
    if ltStrict zero o.minMove then
      le (absolute (ix bc g)) o.minMove && le (subUp one o.minMove) (ix br g)
    else SetBasedNet.step_eq (ix bc g) zero && SetBasedNet.step_eq (ix br g) one
  (cx', Gx', s', C'', d'', still)

/-- The passes `it, it + 1, …` of [1, Prop. 2] on a child: its input set `(cx, Gx)`, error radii
`s`, output `Y` and rows `C β ≤ d`; the input set at the end, `true` when the child is empty. -/
@[step_of SetBasedNet.verify]
def SetBasedNet.step_refine (o : SetBasedNet.VerifyOptions 𝕋) (enclose : Zonotope (Vec 𝕋 n) →
    Zonotope (Vec 𝕋 k)) (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (members : List (Fin P))
    {q : ℕ} :
    ℕ → ℕ → Vector 𝕋 n → Vector (Vector 𝕋 n) q → Vector 𝕋 n → Array (Array 𝕋) → Array 𝕋 →
      Zonotope (Vec 𝕋 k) → Vector 𝕋 n × Vector (Vector 𝕋 n) q × Vector 𝕋 n × Bool
  | 0, _, cx, Gx, s, _, _, _ => (cx, Gx, s, false)
  | fuel + 1, it, cx, Gx, s, C, d, Y =>
    if o.refineIter ≤ it then (cx, Gx, s, false) else
    -- the factor box of the child, the hull over its polytopes
    match SetBasedNet.step_bounds o A b Y C d members with
    | none => (cx, Gx, s, true)
    | some (bl, bu) =>
      let (cx', Gx', s', C'', d'', still) := SetBasedNet.step_rescale o cx Gx s C d Y bl bu
      -- the last pass, or a box that did not move
      if o.refineIter ≤ it + 1 || still then (cx', Gx', s', false) else
      let X : Zonotope (Vec 𝕋 n) := ⟨q, fun j => cx'.get j, fun g j => (Gx'.get g).get j,
        ⟨-(fun j => s'.get j), fun j => s'.get j⟩⟩
      SetBasedNet.step_refine o enclose A b members fuel (it + 1) cx' Gx' s' C'' d''
        (enclose X).materialise

/-- The children of an open set `(x, r)` of case `c`: every combination of the pieces of its
splits, with its rows `rows`, refined, as boxes `(center, radius, case, sides)`, the sides those of
the set, `σ`, and of the pieces; `none` for an empty child. -/
@[step_of SetBasedNet.verify]
def SetBasedNet.step_children (o : SetBasedNet.VerifyOptions 𝕋) (enclose : List SetBasedNet.Side →
    Zonotope (Vec 𝕋 n) → Zonotope (Vec 𝕋 k)) (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K)
    (gens : List (Fin n)) (splits : List (SetBasedNet.Split 𝕋)) (rows : List (Array 𝕋 × 𝕋))
    (sideRow : SetBasedNet.Side → Array 𝕋 × 𝕋) (x r : Vector 𝕋 n) (c : ℕ)
    (σ : List SetBasedNet.Side) (Y : Zonotope (Vec 𝕋 k)) (excl : List Bool) :
    List (Option (Vector 𝕋 n × Vector 𝕋 n × ℕ × List SetBasedNet.Side)) :=
  let m := max 1 o.pieces
  let members := (List.finRange P).filter fun p => !excl.getD p.val true
  -- the input set: its generators, and the radii without one
  let X := Zonotope.ofRadii gens x r
  let Gx : Vector (Vector 𝕋 n) X.h := Vector.ofFn fun g => Vector.ofFn (X.G g)
  let S := splits.map fun S => (S, SetBasedNet.step_sides sideRow S)
  -- every combination of the pieces, refined, then its box
  (List.range (m ^ splits.length)).map fun h =>
    let t := SetBasedNet.step_digits m splits.length h
    let Cd := SetBasedNet.step_pieceRows m S t ++ rows
    let σ' := σ ++ SetBasedNet.step_pieceSides m splits t
    let (cx, G, s, empty) := SetBasedNet.step_refine o (enclose σ') A b members o.refineIter 1 x Gx
      (Vector.ofFn X.I_error.sup) (Cd.map (·.1)).toArray (Cd.map (·.2)).toArray Y
    -- the box of the refined set, its error radii added
    let rad : Vector 𝕋 n := Vector.ofFn fun j =>
      addUp (sumUp fun g => absolute ((G.get g).get j)) (s.get j)
    let l : Vector 𝕋 n := Vector.ofFn fun j => subDown (cx.get j) (rad.get j)
    let u : Vector 𝕋 n := Vector.ofFn fun j => addUp (cx.get j) (rad.get j)
    if empty || (List.finRange n).any (fun j => ltStrict (u.get j) (l.get j)) then none else
      let (xc, rc) := SetBasedNet.centerBox l u
      some (xc, rc, c, σ')


/-- Batch `it` of [1, Alg. 1]: the check (l. 6-8), the falsification (l. 10-13), the split and
the refinement (l. 15-17); the confirmed point, or the children, with the batch's sets and lower
bounds and its counts (verified by the check, empty, point children, refined). -/
@[step_of SetBasedNet.verify]
def SetBasedNet.step_batch (E : SetBasedNet.Enclosures 𝕋 n k)
    (bounding : SetBasedNet.Bounding 𝕋 n) (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : SetBasedNet.Round32 𝕋)
    (lo hi : List (Vec 𝕋 n))
    (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ)
    (o : SetBasedNet.VerifyOptions 𝕋) (it : ℕ)
    (batch : List (Vector 𝕋 n × Vector 𝕋 n × ℕ × List SetBasedNet.Side)) :
    Option (Vec 𝕋 n × Vec 𝕋 k) × List (Vector 𝕋 n × Vector 𝕋 n × ℕ × List SetBasedNet.Side) ×
      List (Vector 𝕋 n × Vector 𝕋 n × ℕ × Array 𝕋 × List (Array 𝕋)) × ℕ × ℕ × ℕ × ℕ :=
  let check := SetBasedNet.checkPoints Φ round32 lo hi A b pc o.maxCandidates
  -- 6. `Y_i ← enclose(Φ, X_i)`
  let Ys := batch.map fun (x, r, _, σ) => (E.enclose σ (Zonotope.ofRadii E.gens x r)).materialise
  -- 7. the lower bounds of the rows, the bounding's, and the polytopes each set excludes (8)
  let checked := bounding ((batch.zip (Ys.map (SetBasedNet.rowLowerBounds A b))).map
    fun ((x, r, c, σ), lower) => (x, r, c, lower, σ))
  let trace := (batch.zip checked).map fun ((x, r, c, _), lower, _, steps) =>
    (x, r, c, lower, steps)
  let opened := ((batch.zip checked).filter fun (_, _, e, _) => e.any (!·)).map
    fun ((x, r, c, σ), _, e, _) =>
      let X := Zonotope.ofRadii (E.openGens x r) x r
      (x, r, c, σ, (E.openEnclose x σ X).materialise, e)
  -- 10-13. the candidates of the open sets, `FALSIFIED(x̃)` if one is confirmed
  let cands := opened.flatMap fun (x, r, c, _, Y, e) =>
    if o.zonotack then
      SetBasedNet.step_vertices A (Zonotope.ofRadii (E.openGens x r) x r) c Y e else [(x, c)]
  match (if opened.isEmpty then none else check cands) with
  | some f => (some f, [], trace, batch.length - opened.length, 0, 0, 0)
  | none =>
    -- 15-16. the children of the open sets, refined
    let kids := opened.zipIdx.flatMap fun ((x, r, c, σ, Y, e), j) =>
      let gens := E.openGens x r
      let X := Zonotope.ofRadii gens x r
      SetBasedNet.step_children o (E.openEnclose x) A b gens (E.splits it j gens x r σ Y)
        (E.openRows it j x σ X) (E.sideRow x σ X) x r c σ Y e
    let live := kids.filterMap id
    let points := live.filter fun (_, r, _) => r.toList.all fun v => SetBasedNet.step_eq v zero
    match (if points.isEmpty then none else check (points.map fun (x, _, c, _) => (x, c))) with
    | some f => (some f, [], trace, batch.length - opened.length, kids.length - live.length, 0,
        kids.length)
    | none => (none, live, trace, batch.length - opened.length, kids.length - live.length,
        points.length, kids.length)

/-- The branch and bound from the queue `Q` (l. 5-22), at most `fuel` batches: the run, its
batches and counts, `verified` when the queue ran empty. -/
@[step_of SetBasedNet.verify]
def SetBasedNet.step_branch (E : SetBasedNet.Enclosures 𝕋 n k)
    (bounding : SetBasedNet.Bounding 𝕋 n) (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : SetBasedNet.Round32 𝕋)
    (lo hi : List (Vec 𝕋 n))
    (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ)
    (o : SetBasedNet.VerifyOptions 𝕋) (run : SetBasedNet.VerifyRun 𝕋 n k) :
    ℕ → List (Vector 𝕋 n × Vector 𝕋 n × ℕ × List SetBasedNet.Side) → SetBasedNet.VerifyRun 𝕋 n k
  | _, [] => { run with verified := true }
  | 0, _ :: _ => run
  | fuel + 1, Q =>
    -- 5. `X_i ← Q.dequeue()`: a batch from the front, or half of it from the back
    let take := min o.batch Q.length
    let front := (take + 1) / 2
    let idx := if o.halfHalf then
        List.range front ++ (List.range (take - front)).map (· + (Q.length - take + front))
      else List.range take
    let batch := idx.filterMap (Q[·]?)
    let keep := (List.range Q.length).filter (· ∉ idx) |>.filterMap (Q[·]?)
    let (found, kids, trace, ver, empt, pts, refd) :=
      SetBasedNet.step_batch E bounding Φ round32 lo hi A b pc o run.iterations batch
    let run' := { run with
      batches := run.batches ++ [trace], iterations := run.iterations + 1,
      boxes := run.boxes + batch.length, checkVerified := run.checkVerified + ver,
      emptyChildren := run.emptyChildren + empt, pointChildren := run.pointChildren + pts,
      refinedChildren := run.refinedChildren + refd }
    match found with
    | some f => { run' with falsified := some f }
    | none =>
      -- 17. `Q.enqueue(…)`, after the queue or before it
      let Q' := if o.append then keep ++ kids else kids ++ keep
      SetBasedNet.step_branch E bounding Φ round32 lo hi A b pc o
        { run' with queuePeak := max run'.queuePeak Q'.length } fuel Q'

/-- The attack `"zonotack"`: the vertices (9) of the root boxes, unrefined, checked once. -/
@[step_of SetBasedNet.verify]
def SetBasedNet.step_attack (E : SetBasedNet.Enclosures 𝕋 n k)
    (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : SetBasedNet.Round32 𝕋) (lo hi : List (Vec 𝕋 n))
    (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ)
    (o : SetBasedNet.VerifyOptions 𝕋)
    (roots : List (Vector 𝕋 n × Vector 𝕋 n × ℕ × List SetBasedNet.Side)) :
    Option (Vec 𝕋 n × Vec 𝕋 k) :=
  SetBasedNet.checkPoints Φ round32 lo hi A b pc o.maxCandidates (roots.flatMap fun (x, r, c, σ) =>
    let X := Zonotope.ofRadii (E.openGens x r) x r
    let Y := (E.openEnclose x σ X).materialise
    let excl := SetBasedNet.excluded K o.margin pc (SetBasedNet.rowLowerBounds A b Y) c
    SetBasedNet.step_vertices A X c Y excl)


-- =====================================  MAIN DEFINITION  ====================================== --

/-- [1, Alg. 1] in CORA.cpp's order, with `verify.cpp`'s attack around it. -/
def SetBasedNet.verify (E : SetBasedNet.Enclosures 𝕋 n k)
    (bounding : SetBasedNet.Bounding 𝕋 n) (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : SetBasedNet.Round32 𝕋)
    (lo hi : List (Vec 𝕋 n))
    (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ)
    (o : SetBasedNet.VerifyOptions 𝕋) : SetBasedNet.VerifyRun 𝕋 n k :=
  -- 1. the root boxes, `((lo + hi) / 2, (hi - lo) / 2)`, case by case: the queue `Q`
  let roots := ((lo.zip hi).zipIdx).map fun ((l, u), c) =>
    let (x, r) := SetBasedNet.outerCenter round32 l u
    (x, r, c, ([] : List SetBasedNet.Side))
  let empty : SetBasedNet.VerifyRun 𝕋 n k := ⟨none, false, [], 0, 0, 0, 0, 0, 0, roots.length⟩
  let branch (fuel : ℕ) (run : SetBasedNet.VerifyRun 𝕋 n k) :=
    SetBasedNet.step_branch E bounding Φ round32 lo hi A b pc o
      { run with iterations := 0, queuePeak := roots.length } fuel roots
  let attack := SetBasedNet.step_attack E Φ round32 lo hi A b pc o roots
  let decided (run : SetBasedNet.VerifyRun 𝕋 n k) := run.verified || run.falsified.isSome
  -- 2. the bounding's first batch, at attack-first with `root_check_first`
  let first := if o.attackFirst && o.rootCheckFirst then branch 1 empty else empty
  if decided first then first else
  -- 3. the attack first, at attack-first
  match (if o.attackFirst then attack else none) with
  | some f => { first with falsified := some f }
  | none =>
    -- 4. the branch and bound
    let run := branch o.maxIter first
    -- 5. the attack again for an open verdict
    if decided run then run else { run with falsified := attack }

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
