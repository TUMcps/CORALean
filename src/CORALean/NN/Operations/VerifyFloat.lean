module

public import CORALean.NN.Definitions.VerifyOptionsFloat
public import CORALean.NN.Definitions.VerifyRunFloat
public import CORALean.NN.Definitions.SetBasedNetEnclosures
public import CORALean.NN.Operations.ZonotopeOfRadii
public import CORALean.NN.Operations.SetBasedNetCenterBox
public import CORALean.NN.Operations.SetBasedNetCheckPoints
public import CORALean.NN.Operations.SetBasedNetExcluded
public import CORALean.NN.Definitions.SetBasedNetBounding
public import CORALean.NN.Operations.SetBasedNetRowLowerBounds
public import CORALean.ContSet.ConZonotope.Float.Operations.FourierMotzkinIter
public import CORALean.ContSet.Zonotope.Float.Operations.Materialise
public import CORALean.Global.Float.Sqrt
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `SetBasedNet.verify` over floats, in CORA.cpp's order

[1, Alg. 1] as CORA.cpp's `ConZonotopeBounding` and `verify.cpp` run it at the bounding
`"conzonotope"`, operation by operation: a queue of boxes in batches, per set the check (8) on
the network's zonotope, the vertices (9) confirmed through `Φ` at binary32 points, the best input
factors cut into pieces, each refined by [1, Prop. 2] with [1, Prop. 3]; the attack `"zonotack"`
around the loop. `VERIFIED` is sound at every sound dtype (`SetBasedNet.verify_verified`): the
bound (8) is rounded down, `enclose`'s error box read, centers, radii and rescaling rounded
outward; at every dtype the rows keep the input factors and a point child stays queued. At
round-to-nearest the rounding terms are zero and the run is CORA.cpp's, bit for bit.

## Inputs
* `E` – the network's output zonotopes and the input generators, in the check and for open sets
* `bounding` – the lower bounds and the excluded polytopes of a batch (CORA.cpp's bounding method)
* `Φ` – the network's function
* `round32` – rounding to binary32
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

-- Authors:       Claude Opus 5.5
-- Written:       03-December-2026
-- Last update:   21-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n k P K : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The natural number `m` as a float, by `m` exact additions of one. -/
@[step_of SetBasedNet.verify]
def SetBasedNet.step_nat : ℕ → 𝕋
  | 0 => zero
  | m + 1 => addUp (SetBasedNet.step_nat m) one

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

/-- The held F-radius gradient of the input generators of `Y` (`exact_backprop` false): the
squared length of generator `g` over `r_g ‖G_y‖_F`, zero where `r_g` is zero. -/
@[step_of SetBasedNet.verify]
def SetBasedNet.step_gradient (o : SetBasedNet.VerifyOptions 𝕋) (Y : Zonotope (Vec 𝕋 k))
    (r : Vector 𝕋 n) : Vector 𝕋 n :=
  let rows : Vector 𝕋 Y.h := Vector.ofFn fun g => sumUp fun j => mulUp (Y.G g j) (Y.G g j)
  let frad := sqrtUp 64 (addUp (sumUp fun g => rows.get g) o.smoothing)
  Vector.ofFn fun g =>
    if SetBasedNet.step_eq (r.get g) zero then zero else
      if h : g.val < Y.h then divUp (rows.get ⟨g.val, h⟩) (mulUp (r.get g) frad) else zero

/-- The input factors split, best first: the first `min dims n` by the input radius
`((x + r) - (x - r)) / 2` or by `(|∇| + offset) r`, ties in index order. -/
@[step_of SetBasedNet.verify]
def SetBasedNet.step_top (o : SetBasedNet.VerifyOptions 𝕋) (Y : Zonotope (Vec 𝕋 k))
    (x r : Vector 𝕋 n) : List (Fin n) :=
  let grad := SetBasedNet.step_gradient o Y r
  let score : Vector 𝕋 n := Vector.ofFn fun j =>
    if o.gradient then mulUp (addUp (absolute (grad.get j)) o.offset) (r.get j)
    else half (subUp (addUp (x.get j) (r.get j)) (subUp (x.get j) (r.get j)))
  ((List.finRange n).mergeSort fun i j => le (score.get j) (score.get i)).take (min o.dims n)

/-- The rows and offsets of combination `t` of the pieces of the factors `top` (`q` columns):
per split its lower row `-e_g ≤ -cut` and its upper row `e_g ≤ cut`, zero where the piece is the
first or the last. -/
@[step_of SetBasedNet.verify]
def SetBasedNet.step_pieceRows (q : ℕ) (cuts : List 𝕋) (top : List (Fin n)) (t : List ℕ) :
    Array (Array 𝕋) × Array 𝕋 :=
  let rows := (top.zip t).flatMap fun (g, i) =>
    let hot : Array 𝕋 := Array.ofFn fun c : Fin q => if c.val = g.val then one else zero
    let lower : Array 𝕋 × 𝕋 :=
      if i = 0 then (Array.replicate q zero, zero) else (hot.map neg, neg (cuts.getD (i - 1) zero))
    let upper : Array 𝕋 × 𝕋 :=
      if i + 1 = cuts.length + 1 then (Array.replicate q zero, zero) else (hot, cuts.getD i zero)
    [lower, upper]
  (rows.map (·.1) |>.toArray, rows.map (·.2) |>.toArray)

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
  let I := ConZonotope.fourierMotzkinIter MO.1 MO.2 o.passes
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
    addUp off (sumUp fun g : Fin q =>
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
best input factors, refined, as boxes `(center, radius, case)`; `none` for an empty child. -/
@[step_of SetBasedNet.verify]
def SetBasedNet.step_children (o : SetBasedNet.VerifyOptions 𝕋) (enclose : Zonotope (Vec 𝕋 n) →
    Zonotope (Vec 𝕋 k)) (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K)
    (gens : List (Fin n)) (x r : Vector 𝕋 n) (c : ℕ) (Y : Zonotope (Vec 𝕋 k)) (excl : List Bool) :
    List (Option (Vector 𝕋 n × Vector 𝕋 n × ℕ)) :=
  -- the factors split and the cuts `-1 + i (2 / pieces)` of `[-1, 1]`
  let split := 1 < o.pieces && 0 < o.dims
  let top := if split then SetBasedNet.step_top o Y
    (Vector.ofFn fun g : Fin gens.length => x.get (gens.get g))
    (Vector.ofFn fun g => r.get (gens.get g)) else []
  let cuts : List 𝕋 := (List.range (o.pieces - 1)).map fun i =>
    addUp (neg one) (mulUp (SetBasedNet.step_nat (i + 1))
      (divUp (SetBasedNet.step_nat 2) (SetBasedNet.step_nat o.pieces)))
  let members := (List.finRange P).filter fun p => !excl.getD p.val true
  -- the input set: its generators, and the radii without one
  let X := Zonotope.ofRadii gens x r
  let Gx : Vector (Vector 𝕋 n) X.h := Vector.ofFn fun g => Vector.ofFn (X.G g)
  -- every combination of the pieces, refined, then its box
  (List.range (o.pieces ^ top.length)).map fun h =>
    let t := SetBasedNet.step_digits o.pieces top.length h
    let (C, d) := SetBasedNet.step_pieceRows Y.h cuts top t
    let (cx, G, s, empty) := SetBasedNet.step_refine o enclose A b members o.refineIter 1 x Gx
      (Vector.ofFn X.I_error.sup) C d Y
    -- the box of the refined set, its error radii added
    let rad : Vector 𝕋 n := Vector.ofFn fun j =>
      addUp (sumUp fun g => absolute ((G.get g).get j)) (s.get j)
    let l : Vector 𝕋 n := Vector.ofFn fun j => subDown (cx.get j) (rad.get j)
    let u : Vector 𝕋 n := Vector.ofFn fun j => addUp (cx.get j) (rad.get j)
    if empty || (List.finRange n).any (fun j => ltStrict (u.get j) (l.get j)) then none else
      let (xc, rc) := SetBasedNet.centerBox l u
      some (xc, rc, c)


/-- One batch of [1, Alg. 1]: the check (l. 6-8), the falsification (l. 10-13), the split and
the refinement (l. 15-17); the confirmed point, or the children, with the batch's sets and lower
bounds and its counts (verified by the check, empty, point children, refined). -/
@[step_of SetBasedNet.verify]
def SetBasedNet.step_batch (E : SetBasedNet.Enclosures 𝕋 n k)
    (bounding : SetBasedNet.Bounding 𝕋 n) (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : 𝕋 → 𝕋)
    (lo hi : List (Vec 𝕋 n))
    (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ)
    (o : SetBasedNet.VerifyOptions 𝕋) (batch : List (Vector 𝕋 n × Vector 𝕋 n × ℕ)) :
    Option (Vec 𝕋 n × Vec 𝕋 k) × List (Vector 𝕋 n × Vector 𝕋 n × ℕ) ×
      List (Vector 𝕋 n × Vector 𝕋 n × ℕ × Array 𝕋) × ℕ × ℕ × ℕ × ℕ :=
  let check := SetBasedNet.checkPoints Φ round32 lo hi A b pc o.maxCandidates
  -- 6. `Y_i ← enclose(Φ, X_i)`
  let Ys := batch.map fun (x, r, _) => (E.enclose (Zonotope.ofRadii E.gens x r)).materialise
  -- 7. the lower bounds of the rows, the bounding's, and the polytopes each set excludes (8)
  let checked := bounding ((batch.zip (Ys.map (SetBasedNet.rowLowerBounds A b))).map
    fun ((x, r, c), lower) => (x, r, c, lower))
  let trace := (batch.zip checked).map fun ((x, r, c), lower, _) => (x, r, c, lower)
  let opened := ((batch.zip checked).filter fun (_, _, e) => e.any (!·)).map
    fun ((x, r, c), _, e) =>
      let X := Zonotope.ofRadii (E.openGens x r) x r
      (x, r, c, (E.openEnclose x X).materialise, e)
  -- 10-13. the candidates of the open sets, `FALSIFIED(x̃)` if one is confirmed
  let cands := opened.flatMap fun (x, r, c, Y, e) =>
    if o.zonotack then
      SetBasedNet.step_vertices A (Zonotope.ofRadii (E.openGens x r) x r) c Y e else [(x, c)]
  match (if opened.isEmpty then none else check cands) with
  | some f => (some f, [], trace, batch.length - opened.length, 0, 0, 0)
  | none =>
    -- 15-16. the children of the open sets, refined
    let kids := opened.flatMap fun (x, r, c, Y, e) =>
      SetBasedNet.step_children o (E.openEnclose x) A b (E.openGens x r) x r c Y e
    let live := kids.filterMap id
    let points := live.filter fun (_, r, _) => r.toList.all fun v => SetBasedNet.step_eq v zero
    match (if points.isEmpty then none else check (points.map fun (x, _, c) => (x, c))) with
    | some f => (some f, [], trace, batch.length - opened.length, kids.length - live.length, 0,
        kids.length)
    | none => (none, live, trace, batch.length - opened.length, kids.length - live.length,
        points.length, kids.length)

/-- The branch and bound from the queue `Q` (l. 5-22), at most `fuel` batches: the run, its
batches and counts, `verified` when the queue ran empty. -/
@[step_of SetBasedNet.verify]
def SetBasedNet.step_branch (E : SetBasedNet.Enclosures 𝕋 n k)
    (bounding : SetBasedNet.Bounding 𝕋 n) (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : 𝕋 → 𝕋)
    (lo hi : List (Vec 𝕋 n))
    (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ)
    (o : SetBasedNet.VerifyOptions 𝕋) (run : SetBasedNet.VerifyRun 𝕋 n k) :
    ℕ → List (Vector 𝕋 n × Vector 𝕋 n × ℕ) → SetBasedNet.VerifyRun 𝕋 n k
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
      SetBasedNet.step_batch E bounding Φ round32 lo hi A b pc o batch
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
    (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : 𝕋 → 𝕋) (lo hi : List (Vec 𝕋 n))
    (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ)
    (o : SetBasedNet.VerifyOptions 𝕋) (roots : List (Vector 𝕋 n × Vector 𝕋 n × ℕ)) :
    Option (Vec 𝕋 n × Vec 𝕋 k) :=
  SetBasedNet.checkPoints Φ round32 lo hi A b pc o.maxCandidates (roots.flatMap fun (x, r, c) =>
    let X := Zonotope.ofRadii (E.openGens x r) x r
    let Y := (E.openEnclose x X).materialise
    let excl := SetBasedNet.excluded K o.margin pc (SetBasedNet.rowLowerBounds A b Y) c
    SetBasedNet.step_vertices A X c Y excl)


-- =====================================  MAIN DEFINITION  ====================================== --

/-- [1, Alg. 1] in CORA.cpp's order, with `verify.cpp`'s attack around it. -/
def SetBasedNet.verify (E : SetBasedNet.Enclosures 𝕋 n k)
    (bounding : SetBasedNet.Bounding 𝕋 n) (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : 𝕋 → 𝕋)
    (lo hi : List (Vec 𝕋 n))
    (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ)
    (o : SetBasedNet.VerifyOptions 𝕋) : SetBasedNet.VerifyRun 𝕋 n k :=
  -- 1. the root boxes, `((lo + hi) / 2, (hi - lo) / 2)`, case by case: the queue `Q`
  let roots := ((lo.zip hi).zipIdx).map fun ((l, u), c) =>
    let (x, r) := SetBasedNet.centerBox (Vector.ofFn l) (Vector.ofFn u)
    (x, r, c)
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
