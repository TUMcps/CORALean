module

public import CORALean.NN.Definitions.VerifyOptionsFloat
public import CORALean.NN.Definitions.VerifyRunFloat
public import CORALean.ContSet.ConZonotope.Float.Operations.FourierMotzkinIter
public import CORALean.ContSet.Zonotope.Float.Operations.Materialise
public import CORALean.Global.Float.Sqrt
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `SetBasedNet.verify` over floats, in CORA.cpp's order

[1, Alg. 1] as CORA.cpp's `ConZonotopeBounding` and `verify.cpp` run it at the bounding
`"conzonotope"`, operation by operation: a queue of boxes in batches, per set the check (8) on
`enclose`'s zonotope, the vertices (9) confirmed through `Φ` at binary32 points, the best input
factors cut into pieces, each refined by [1, Prop. 2] with [1, Prop. 3]; the attack `"zonotack"`
around the loop. `VERIFIED` is sound at every sound dtype (`SetBasedNet.verify_verified`): the
bound (8) is rounded down, `enclose`'s error box read, centers, radii and rescaling rounded
outward, a point child kept. At round-to-nearest (`step_nearest`) those additions are skipped and
both directions round alike: the run is CORA.cpp's, bit for bit.

## Inputs
* `enclose` – the network's output zonotope of an input zonotope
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
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n k P K : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- Whether `addUp` rounds to nearest, as CORA.cpp's arithmetic does: `1 + 2⁻⁶⁴` rounds back to
`1`. Never at a sound dtype, where the sum rounds up above `1`. -/
@[step_of SetBasedNet.verify]
def SetBasedNet.step_nearest : Bool := le (addUp (one : 𝕋) strictMargin) one

/-- The bound `Σ_j |a_j| ρ_j` of `|a e|` over the error box `I`, `ρ_j = max(sup_j, -inf_j)`. -/
@[step_of SetBasedNet.verify]
def SetBasedNet.step_errorBound (I : Interval (Vec 𝕋 k)) (a : Vec 𝕋 k) : 𝕋 :=
  sumUp fun j => mulUp (absolute (a j)) (maximum (I.sup j) (neg (I.inf j)))

/-- The box `[l, u]` as its center `(u + l)/2`, rounded up, and radii `(u - l)/2` widened by the
center's rounding, so that `[x - r, x + r]` holds `[l, u]` (none at round-to-nearest). -/
@[step_of SetBasedNet.verify]
def SetBasedNet.step_box (l u : Vector 𝕋 n) : Vector 𝕋 n × Vector 𝕋 n :=
  let near := SetBasedNet.step_nearest (𝕋 := 𝕋)
  (Vector.ofFn fun j => half (addUp (u.get j) (l.get j)),
    Vector.ofFn fun j => half (if near then subUp (u.get j) (l.get j) else
      addUp (subUp (u.get j) (l.get j))
        (subUp (addUp (u.get j) (l.get j)) (addDown (u.get j) (l.get j)))))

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

/-- The least of the values, the first of equal ones, `none` for none. -/
@[step_of SetBasedNet.verify]
def SetBasedNet.step_least (xs : List 𝕋) : Option 𝕋 :=
  xs.foldl (fun m x => match m with
    | none => some x
    | some a => some (minimum a x)) none

/-- The largest of the values, the first of equal ones, `none` for none. -/
@[step_of SetBasedNet.verify]
def SetBasedNet.step_largest (xs : List 𝕋) : Option 𝕋 :=
  xs.foldl (fun m x => match m with
    | none => some x
    | some a => some (maximum x a)) none

/-- The zonotope of the box `(x, r)`: center `x`, one generator `r_j e_j` per input. -/
@[step_of SetBasedNet.verify]
def SetBasedNet.step_input (x r : Vector 𝕋 n) : Zonotope (Vec 𝕋 n) :=
  ⟨n, fun i => x.get i, fun g j => if g = j then r.get g else zero,
    ⟨fun _ => zero, fun _ => zero⟩⟩

/-- Generator `g` of `Y`, zero beyond its generators. -/
@[step_of SetBasedNet.verify]
def SetBasedNet.step_gen (Y : Zonotope (Vec 𝕋 k)) (g : ℕ) : Vec 𝕋 k :=
  if h : g < Y.h then Y.G ⟨g, h⟩ else fun _ => zero

/-- The lower bound `A_k c - Σ_g |A_k G_g| - b_k - Σ_j |A_kj| ρ_j` of every row over `Y`, its error
box's radii `ρ`, polytope by polytope, rounded down (no error box at round-to-nearest). -/
@[step_of SetBasedNet.verify]
def SetBasedNet.step_lower (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K)
    (Y : Zonotope (Vec 𝕋 k)) : Array 𝕋 :=
  let near := SetBasedNet.step_nearest (𝕋 := 𝕋)
  ((List.finRange P).flatMap fun p => (List.finRange K).map fun r =>
    -- `|A_k G_g|` bounded through both roundings of the product
    let gens := if near then sumUp fun g : Fin Y.h => absolute (dotUp (Y.G g) (A p r)) else
      sumUp fun g : Fin Y.h =>
        maximum (absolute (dotUp (Y.G g) (A p r))) (absolute (dotDown (Y.G g) (A p r)))
    let low := subDown (subDown (dotDown Y.c (A p r)) gens) (b p r)
    if near then low else subDown low (SetBasedNet.step_errorBound Y.I_error (A p r))).toArray

/-- The polytopes a set excludes: a row above `margin` (Eq. 8), or another case than `c`. -/
@[step_of SetBasedNet.verify]
def SetBasedNet.step_excluded (K : ℕ) (margin : 𝕋) (pc : Fin P → ℕ) (lower : Array 𝕋) (c : ℕ) :
    List Bool :=
  (List.finRange P).map fun p =>
    (List.finRange K).any (fun r => ltStrict margin (lower.getD (p.val * K + r.val) zero)) ||
      pc p != c

/-- The vertices (9) of a box's open polytopes, row by row: `x + Σ_g -sign(A_k G_y,g) r_g e_g`
over the input factors `g`, each with the case `c`. -/
@[step_of SetBasedNet.verify]
def SetBasedNet.step_vertices (A : Fin P → Mat 𝕋 K k) (x r : Vector 𝕋 n) (c : ℕ)
    (Y : Zonotope (Vec 𝕋 k)) (excl : List Bool) : List (Vector 𝕋 n × ℕ) :=
  (List.finRange P).flatMap fun p =>
    if excl.getD p.val true then [] else (List.finRange K).map fun row =>
      let s : Vector 𝕋 n := Vector.ofFn fun g =>
        neg (SetBasedNet.step_sign (dotUp (SetBasedNet.step_gen Y g.val) (A p row)))
      (Vector.ofFn fun j => addUp (x.get j)
        (sumUp fun g : Fin n => mulUp (s.get g) (if g = j then r.get g else zero)), c)

/-- The loss of the point `x` of case `c`: the least over the case's polytopes of their largest
row `A_k y - b_k`, `y = Φ x` (`none`: no polytope). -/
@[step_of SetBasedNet.verify]
def SetBasedNet.step_loss (Φ : Vec 𝕋 n → Vec 𝕋 k) (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K)
    (pc : Fin P → ℕ) (x : Vector 𝕋 n) (c : ℕ) : Option 𝕋 :=
  let y : Vector 𝕋 k := Vector.ofFn (Φ fun j => x.get j)
  SetBasedNet.step_least ((List.finRange P).filterMap fun p =>
    if pc p == c then SetBasedNet.step_largest ((List.finRange K).map fun r =>
      subUp (dotUp (fun j => y.get j) (A p r)) (b p r)) else none)

/-- CORA.cpp's default confirm: the point rounded to binary32 lies in a case's box and its output
`Φ x` in a polytope of that case, each row summed from the left. -/
@[step_of SetBasedNet.verify]
def SetBasedNet.step_confirm (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : 𝕋 → 𝕋) (lo hi : List (Vec 𝕋 n))
    (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ) (x : Vector 𝕋 n) :
    Option (Vec 𝕋 n × Vec 𝕋 k) :=
  let x32 : Vector 𝕋 n := x.map round32
  let y : Vector 𝕋 k := Vector.ofFn (Φ fun j => x32.get j)
  let hits := ((lo.zip hi).zipIdx).any fun ((l, u), c) =>
    (List.finRange n).all (fun i =>
      le (round32 (l i)) (x32.get i) && le (x32.get i) (round32 (u i)))
      && (List.finRange P).any fun p => pc p == c && (List.finRange K).all fun r =>
        le ((List.finRange k).foldl (fun s j => addUp s (mulUp (A p r j) (y.get j))) zero) (b p r)
  if hits then some (fun j => x32.get j, fun j => y.get j) else none

/-- `priv_check_points`: the points clamped to the boxes of their cases, those of a loss at most
zero by the least loss (stable), at most `m` of them confirmed in turn; the first confirmed. -/
@[step_of SetBasedNet.verify]
def SetBasedNet.step_check (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : 𝕋 → 𝕋) (lo hi : List (Vec 𝕋 n))
    (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ) (m : ℕ)
    (pts : List (Vector 𝕋 n × ℕ)) : Option (Vec 𝕋 n × Vec 𝕋 k) :=
  let zeroV : Vec 𝕋 n := fun _ => zero
  let clamped := pts.map fun (x, c) =>
    let l := lo.getD c zeroV
    let u := hi.getD c zeroV
    (Vector.ofFn fun j =>
      let a := if ltStrict (l j) (x.get j) then x.get j else l j
      if ltStrict a (u j) then a else u j, c)
  let scored := clamped.filterMap fun (x, c) => match SetBasedNet.step_loss Φ A b pc x c with
    | some v => if le v zero then some (x, v) else none
    | none => none
  let ranked := (scored.mergeSort fun s t => le s.2 t.2).take m
  ranked.findSome? fun (x, _) => SetBasedNet.step_confirm Φ round32 lo hi A b pc x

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
`A_k G_y` (neither at round-to-nearest), then `C` and `d`. -/
@[step_of SetBasedNet.verify]
def SetBasedNet.step_polyRows (o : SetBasedNet.VerifyOptions 𝕋) (A : Fin P → Mat 𝕋 K k)
    (b : Fin P → Vec 𝕋 K) (Y : Zonotope (Vec 𝕋 k)) (C : Array (Array 𝕋)) (d : Array 𝕋)
    (p : Fin P) : Mat 𝕋 (K + C.size) Y.h × Vec 𝕋 (K + C.size) :=
  let near := SetBasedNet.step_nearest (𝕋 := 𝕋)
  let rowsA : Array (Array 𝕋) :=
    Array.ofFn fun r : Fin K => Array.ofFn fun g : Fin Y.h => dotUp (A p r) (Y.G g)
  let rows := rowsA ++ C
  let dA : Array 𝕋 := Array.ofFn fun r : Fin K =>
    let off := addUp (subUp (b p r) (dotDown (A p r) Y.c)) o.margin
    if near then off else addUp (addUp off (SetBasedNet.step_errorBound Y.I_error (A p r)))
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
  | _ => some (Vector.ofFn fun g => (SetBasedNet.step_least (boxes.map (·.1.get g))).getD zero,
      Vector.ofFn fun g => (SetBasedNet.step_largest (boxes.map (·.2.get g))).getD zero)

/-- One pass of [1, Prop. 2] on a child, to its factor box `[bl, bu]`: the input set `(cx, Gx)`
rescaled, its error radii `s` (the rescaling's rounding), the rows `C β ≤ d` (input factors only,
but at round-to-nearest) and whether the box did not move (by at most `minMove`). -/
@[step_of SetBasedNet.verify]
def SetBasedNet.step_rescale (o : SetBasedNet.VerifyOptions 𝕋) (it : ℕ) (cx : Vector 𝕋 n)
    (Gx : Vector (Vector 𝕋 n) n) (s : Vector 𝕋 n) (C : Array (Array 𝕋)) (d : Array 𝕋)
    (Y : Zonotope (Vec 𝕋 k)) (bl bu : Vector 𝕋 Y.h) :
    Vector 𝕋 n × Vector (Vector 𝕋 n) n × Vector 𝕋 n × Array (Array 𝕋) × Array 𝕋 × Bool :=
  let near := SetBasedNet.step_nearest (𝕋 := 𝕋)
  let (bc, br) := SetBasedNet.step_box bl bu
  let ix (v : Vector 𝕋 Y.h) (g : ℕ) : 𝕋 := if h : g < Y.h then v.get ⟨g, h⟩ else zero
  -- the input set rescaled to the box, `c_x + G_x β_c`, `G_x Diag(β_r)`, and its rounding
  let cx' : Vector 𝕋 n := Vector.ofFn fun j =>
    addUp (cx.get j) (sumUp fun g : Fin n => mulUp (ix bc g.val) ((Gx.get g).get j))
  let Gx' : Vector (Vector 𝕋 n) n :=
    Vector.ofFn fun g => (Gx.get g).map fun v => mulUp v (ix br g.val)
  let s' : Vector 𝕋 n := if near then s else Vector.ofFn fun j =>
    addUp (addUp (s.get j) (subUp (cx'.get j) (addDown (cx.get j)
        (sumDown fun g : Fin n => mulDown (ix bc g.val) ((Gx.get g).get j)))))
      (sumUp fun g : Fin n => subUp (mulUp ((Gx.get g).get j) (ix br g.val))
        (mulDown ((Gx.get g).get j) (ix br g.val)))
  -- the rows to the new box, `d - C β_c`, `C Diag(β_r)`, and their rounding
  let d' : Array 𝕋 := if near then (C.zip d).map fun (row, e) =>
      subUp e (sumUp fun g : Fin Y.h => mulUp (row.getD g.val zero) (bc.get g))
    else (C.zip d).map fun (row, e) =>
      addUp (subUp e (sumDown fun g : Fin n => mulDown (row.getD g.val zero) (ix bc g.val)))
        (sumUp fun g : Fin n => subUp (mulUp (row.getD g.val zero) (ix br g.val))
          (mulDown (row.getD g.val zero) (ix br g.val)))
  let C' : Array (Array 𝕋) := C.map fun row => row.mapIdx fun g v => mulUp v (ix br g)
  -- the stale factors dropped: once at round-to-nearest, by `project`; always otherwise
  let project := it = 1 && o.project && n < Y.h
  let d'' : Array 𝕋 := if project then (C'.zip d').map fun (row, e) =>
      addUp e (sumUp fun g : Fin (Y.h - n) => absolute (row.getD (n + g.val) zero)) else d'
  let C'' : Array (Array 𝕋) := if project || !near then
    C'.map fun row => row.mapIdx fun g v => if g < n then v else zero else C'
  let still := (List.range n).all fun g =>
    if ltStrict zero o.minMove then
      le (absolute (ix bc g)) o.minMove && le (subUp one o.minMove) (ix br g)
    else SetBasedNet.step_eq (ix bc g) zero && SetBasedNet.step_eq (ix br g) one
  (cx', Gx', s', C'', d'', still)

/-- The passes `it, it + 1, …` of [1, Prop. 2] on a child: its input set `(cx, Gx)`, error radii
`s`, output `Y` and rows `C β ≤ d`; the input set at the end, `true` when the child is empty. -/
@[step_of SetBasedNet.verify]
def SetBasedNet.step_refine (o : SetBasedNet.VerifyOptions 𝕋) (enclose : Zonotope (Vec 𝕋 n) →
    Zonotope (Vec 𝕋 k)) (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (members : List (Fin P)) :
    ℕ → ℕ → Vector 𝕋 n → Vector (Vector 𝕋 n) n → Vector 𝕋 n → Array (Array 𝕋) → Array 𝕋 →
      Zonotope (Vec 𝕋 k) → Vector 𝕋 n × Vector (Vector 𝕋 n) n × Vector 𝕋 n × Bool
  | 0, _, cx, Gx, s, _, _, _ => (cx, Gx, s, false)
  | fuel + 1, it, cx, Gx, s, C, d, Y =>
    if o.refineIter ≤ it then (cx, Gx, s, false) else
    -- the factor box of the child, the hull over its polytopes
    match SetBasedNet.step_bounds o A b Y C d members with
    | none => (cx, Gx, s, true)
    | some (bl, bu) =>
      let (cx', Gx', s', C'', d'', still) := SetBasedNet.step_rescale o it cx Gx s C d Y bl bu
      -- the last pass, or a box that did not move
      if o.refineIter ≤ it + 1 || still then (cx', Gx', s', false) else
      let X : Zonotope (Vec 𝕋 n) := ⟨n, fun j => cx'.get j, fun g j => (Gx'.get g).get j,
        if SetBasedNet.step_nearest (𝕋 := 𝕋) then ⟨fun _ => zero, fun _ => zero⟩
        else ⟨-(fun j => s'.get j), fun j => s'.get j⟩⟩
      SetBasedNet.step_refine o enclose A b members fuel (it + 1) cx' Gx' s' C'' d''
        (enclose X).materialise

/-- The children of an open set `(x, r)` of case `c`: every combination of the pieces of its
best input factors, refined, as boxes `(center, radius, case)`; `none` for an empty child. -/
@[step_of SetBasedNet.verify]
def SetBasedNet.step_children (o : SetBasedNet.VerifyOptions 𝕋) (enclose : Zonotope (Vec 𝕋 n) →
    Zonotope (Vec 𝕋 k)) (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K)
    (x r : Vector 𝕋 n) (c : ℕ) (Y : Zonotope (Vec 𝕋 k)) (excl : List Bool) :
    List (Option (Vector 𝕋 n × Vector 𝕋 n × ℕ)) :=
  -- the factors split and the cuts `-1 + i (2 / pieces)` of `[-1, 1]`
  let near := SetBasedNet.step_nearest (𝕋 := 𝕋)
  let split := 1 < o.pieces && 0 < o.dims
  let top := if split then SetBasedNet.step_top o Y x r else []
  let cuts : List 𝕋 := (List.range (o.pieces - 1)).map fun i =>
    addUp (neg one) (mulUp (SetBasedNet.step_nat (i + 1))
      (divUp (SetBasedNet.step_nat 2) (SetBasedNet.step_nat o.pieces)))
  let members := (List.finRange P).filter fun p => !excl.getD p.val true
  let Gx : Vector (Vector 𝕋 n) n :=
    Vector.ofFn fun g => Vector.ofFn fun j => if g = j then r.get g else zero
  -- every combination of the pieces, refined, then its box
  (List.range (o.pieces ^ top.length)).map fun h =>
    let t := SetBasedNet.step_digits o.pieces top.length h
    let (C, d) := SetBasedNet.step_pieceRows Y.h cuts top t
    let (cx, G, s, empty) := SetBasedNet.step_refine o enclose A b members o.refineIter 1 x Gx
      (Vector.ofFn fun _ => zero) C d Y
    -- the box of the refined set, its error radii added
    let rad : Vector 𝕋 n := Vector.ofFn fun j =>
      let v := sumUp fun g : Fin n => absolute ((G.get g).get j)
      if near then v else addUp v (s.get j)
    let l : Vector 𝕋 n := Vector.ofFn fun j => subDown (cx.get j) (rad.get j)
    let u : Vector 𝕋 n := Vector.ofFn fun j => addUp (cx.get j) (rad.get j)
    if empty || (List.finRange n).any (fun j => ltStrict (u.get j) (l.get j)) then none else
      let (xc, rc) := SetBasedNet.step_box l u
      some (xc, rc, c)


/-- One batch of [1, Alg. 1]: the check (l. 6-8), the falsification (l. 10-13), the split and
the refinement (l. 15-17); the confirmed point, or the children, with the batch's sets and lower
bounds and its counts (verified by the check, empty, point children, refined). -/
@[step_of SetBasedNet.verify]
def SetBasedNet.step_batch (enclose : Zonotope (Vec 𝕋 n) → Zonotope (Vec 𝕋 k))
    (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : 𝕋 → 𝕋) (lo hi : List (Vec 𝕋 n))
    (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ)
    (o : SetBasedNet.VerifyOptions 𝕋) (batch : List (Vector 𝕋 n × Vector 𝕋 n × ℕ)) :
    Option (Vec 𝕋 n × Vec 𝕋 k) × List (Vector 𝕋 n × Vector 𝕋 n × ℕ) ×
      List (Vector 𝕋 n × Vector 𝕋 n × ℕ × Array 𝕋) × ℕ × ℕ × ℕ × ℕ :=
  let check := SetBasedNet.step_check Φ round32 lo hi A b pc o.maxCandidates
  -- 6. `Y_i ← enclose(Φ, X_i)`
  let Ys := batch.map fun (x, r, _) => (enclose (SetBasedNet.step_input x r)).materialise
  -- 7. the lower bounds of the rows, and the polytopes each set excludes (8)
  let lowers := Ys.map (SetBasedNet.step_lower A b)
  let sets := (batch.zip (Ys.zip lowers)).map fun ((x, r, c), Y, lw) =>
    (x, r, c, Y, SetBasedNet.step_excluded K o.margin pc lw c)
  let trace := (batch.zip lowers).map fun ((x, r, c), lw) => (x, r, c, lw)
  let opened := sets.filter fun (_, _, _, _, e) => e.any (!·)
  -- 10-13. the candidates of the open sets, `FALSIFIED(x̃)` if one is confirmed
  let cands := opened.flatMap fun (x, r, c, Y, e) =>
    if o.zonotack then SetBasedNet.step_vertices A x r c Y e else [(x, c)]
  match (if opened.isEmpty then none else check cands) with
  | some f => (some f, [], trace, batch.length - opened.length, 0, 0, 0)
  | none =>
    -- 15-16. the children of the open sets, refined
    let kids := opened.flatMap fun (x, r, c, Y, e) =>
      SetBasedNet.step_children o enclose A b x r c Y e
    let live := kids.filterMap id
    let points := live.filter fun (_, r, _) => r.toList.all fun v => SetBasedNet.step_eq v zero
    -- a point child is dropped at round-to-nearest only, where `Φ` stands for the network
    let rest := if SetBasedNet.step_nearest (𝕋 := 𝕋) then
      live.filter fun (_, r, _) => !r.toList.all fun v => SetBasedNet.step_eq v zero else live
    match (if points.isEmpty then none else check (points.map fun (x, _, c) => (x, c))) with
    | some f => (some f, [], trace, batch.length - opened.length, kids.length - live.length, 0,
        kids.length)
    | none => (none, rest, trace, batch.length - opened.length, kids.length - live.length,
        points.length, kids.length)

/-- The branch and bound from the queue `Q` (l. 5-22), at most `fuel` batches: the run, its
batches and counts, `verified` when the queue ran empty. -/
@[step_of SetBasedNet.verify]
def SetBasedNet.step_branch (enclose : Zonotope (Vec 𝕋 n) → Zonotope (Vec 𝕋 k))
    (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : 𝕋 → 𝕋) (lo hi : List (Vec 𝕋 n))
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
      SetBasedNet.step_batch enclose Φ round32 lo hi A b pc o batch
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
      SetBasedNet.step_branch enclose Φ round32 lo hi A b pc o
        { run' with queuePeak := max run'.queuePeak Q'.length } fuel Q'

/-- The attack `"zonotack"`: the vertices (9) of the root boxes, unrefined, checked once. -/
@[step_of SetBasedNet.verify]
def SetBasedNet.step_attack (enclose : Zonotope (Vec 𝕋 n) → Zonotope (Vec 𝕋 k))
    (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : 𝕋 → 𝕋) (lo hi : List (Vec 𝕋 n))
    (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ)
    (o : SetBasedNet.VerifyOptions 𝕋) (roots : List (Vector 𝕋 n × Vector 𝕋 n × ℕ)) :
    Option (Vec 𝕋 n × Vec 𝕋 k) :=
  SetBasedNet.step_check Φ round32 lo hi A b pc o.maxCandidates (roots.flatMap fun (x, r, c) =>
    let Y := (enclose (SetBasedNet.step_input x r)).materialise
    let excl := SetBasedNet.step_excluded K o.margin pc (SetBasedNet.step_lower A b Y) c
    SetBasedNet.step_vertices A x r c Y excl)


-- =====================================  MAIN DEFINITION  ====================================== --

/-- [1, Alg. 1] in CORA.cpp's order, with `verify.cpp`'s attack around it. -/
def SetBasedNet.verify (enclose : Zonotope (Vec 𝕋 n) → Zonotope (Vec 𝕋 k))
    (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : 𝕋 → 𝕋) (lo hi : List (Vec 𝕋 n))
    (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ)
    (o : SetBasedNet.VerifyOptions 𝕋) : SetBasedNet.VerifyRun 𝕋 n k :=
  -- 1. the root boxes, `((lo + hi) / 2, (hi - lo) / 2)`, case by case: the queue `Q`
  let roots := ((lo.zip hi).zipIdx).map fun ((l, u), c) =>
    let (x, r) := SetBasedNet.step_box (Vector.ofFn l) (Vector.ofFn u)
    (x, r, c)
  let empty : SetBasedNet.VerifyRun 𝕋 n k := ⟨none, false, [], 0, 0, 0, 0, 0, 0, roots.length⟩
  let branch (fuel : ℕ) (run : SetBasedNet.VerifyRun 𝕋 n k) :=
    SetBasedNet.step_branch enclose Φ round32 lo hi A b pc o
      { run with iterations := 0, queuePeak := roots.length } fuel roots
  let attack := SetBasedNet.step_attack enclose Φ round32 lo hi A b pc o roots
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
