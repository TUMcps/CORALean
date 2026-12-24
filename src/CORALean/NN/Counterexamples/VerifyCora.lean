module

public import CORALean.NN.Definitions.VerifyOptionsFloat
public import CORALean.NN.Definitions.VerifyRunFloat
public import CORALean.ContSet.ConZonotope.Float.Operations.FourierMotzkinIter
public import CORALean.ContSet.Zonotope.Float.Operations.Materialise
public import CORALean.ContSet.Zonotope.Float.Theorems.Basic
public import CORALean.Global.Float.Sqrt
public import CORALean.Global.StepOf
public import CORALean.Global.Float.Instances.Dyadic.Instances
public import CORALean.Global.Float.Instances.Dyadic.Theorems.ToRealDef
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# `SetBasedNet.verifyCora`: CORA.cpp's verify loop, every operation rounded as at round-to-nearest

[1, Alg. 1] as CORA.cpp's `ConZonotopeBounding` (`priv_verify_zonotack.cpp`) and `verify.cpp` run
it at the bounding `"conzonotope"`, operation by operation and in its order, each rounded "up" as
CORA.cpp's loop rounds at round-to-nearest: the lower bound (8) of a row, `A c - Σ|A G| - b`, the
centers and radii of the boxes and the refinement's rescaling; the error box of `enclose` unread,
the point children dropped. It is `SetBasedNet.verify` before its `VERIFIED` was made sound, and
the same run at round-to-nearest.

# Its `VERIFIED` is unsound at a guaranteed dtype

At a dtype whose `Up` rounds up (`dyadic:2`, served as guaranteed), the lower bound (8) is rounded
up too. With the identity network (`enclose` and `Φ` the identity), the box `[1, 2]` and the unsafe
set `(3/2) y ≤ 3/2`: the root is `c = 3/2`, `G = 1/2`; `A c = 9/4` rounds up to `3`, `3 - 3/4`
rounds up to `3`, so the bound is `3/2 > 0` and the run reports `VERIFIED`, though the input
`x = 1` has `(3/2) x ≤ 3/2`. `SetBasedNet.verify` rounds the bound down, reads the error box and
rounds the rescaling outward (`SetBasedNet.verify_verified`).

## Inputs
* none

## Hypotheses
* none

## Conclusion
* the run verifies, yet an input of the box has its output in the unsafe set

## References

* [1] [L. Koller, T. Ladner and M. Althoff. "Out of the Shadows: Exploring a Latent Space for Neural
      Network Verification". Proceedings of the International Conference on Learning
      Representations, 2026.](../../../../references/2026/koller-iclr-latent-space.md)
-/

-- Authors:       Claude Opus 5.5, Claude Sonnet 5.6
-- Written:       21-December-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] {n k P K : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The natural number `m` as a float, by `m` exact additions of one. -/
@[step_of SetBasedNet.verifyCora]
def SetBasedNet.step_natCora : ℕ → 𝕋
  | 0 => zero
  | m + 1 => addUp (SetBasedNet.step_natCora m) one

/-- `-1`, `0` or `1`: the sign of `a`, `0` at zero. -/
@[step_of SetBasedNet.verifyCora]
def SetBasedNet.step_signCora (a : 𝕋) : 𝕋 :=
  if ltStrict zero a then one else if ltStrict a zero then neg one else zero

/-- Whether `a` and `b` are equal. -/
@[step_of SetBasedNet.verifyCora]
def SetBasedNet.step_eqCora (a b : 𝕋) : Bool := le a b && le b a

/-- The first least of the values, `none` for none. -/
@[step_of SetBasedNet.verifyCora]
def SetBasedNet.step_leastCora (xs : List 𝕋) : Option 𝕋 :=
  xs.foldl (fun m x => match m with
    | none => some x
    | some a => some (if ltStrict x a then x else a)) none

/-- The first largest of the values, `none` for none. -/
@[step_of SetBasedNet.verifyCora]
def SetBasedNet.step_largestCora (xs : List 𝕋) : Option 𝕋 :=
  xs.foldl (fun m x => match m with
    | none => some x
    | some a => some (if ltStrict a x then x else a)) none

/-- The zonotope of the box `(x, r)`: center `x`, one generator `r_j e_j` per input. -/
@[step_of SetBasedNet.verifyCora]
def SetBasedNet.step_inputCora (x r : Vector 𝕋 n) : Zonotope (Vec 𝕋 n) :=
  ⟨n, fun i => x.get i, fun g j => if g = j then r.get g else zero,
    ⟨fun _ => zero, fun _ => zero⟩⟩

/-- Generator `g` of `Y`, zero beyond its generators. -/
@[step_of SetBasedNet.verifyCora]
def SetBasedNet.step_genCora (Y : Zonotope (Vec 𝕋 k)) (g : ℕ) : Vec 𝕋 k :=
  if h : g < Y.h then Y.G ⟨g, h⟩ else fun _ => zero

/-- The lower bound `A_k c - Σ_g |A_k G_g| - b_k` of every row over `Y`, polytope by polytope. -/
@[step_of SetBasedNet.verifyCora]
def SetBasedNet.step_lowerCora (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K)
    (Y : Zonotope (Vec 𝕋 k)) : Array 𝕋 :=
  ((List.finRange P).flatMap fun p => (List.finRange K).map fun r =>
    subUp (subUp (dotUp Y.c (A p r)) (sumUp fun g : Fin Y.h => absolute (dotUp (Y.G g) (A p r))))
      (b p r)).toArray

/-- The polytopes a set excludes: a row above `margin` (Eq. 8), or another case than `c`. -/
@[step_of SetBasedNet.verifyCora]
def SetBasedNet.step_excludedCora (K : ℕ) (margin : 𝕋) (pc : Fin P → ℕ) (lower : Array 𝕋) (c : ℕ) :
    List Bool :=
  (List.finRange P).map fun p =>
    (List.finRange K).any (fun r => ltStrict margin (lower.getD (p.val * K + r.val) zero)) ||
      pc p != c

/-- The vertices (9) of a box's open polytopes, row by row: `x + Σ_g -sign(A_k G_y,g) r_g e_g`
over the input factors `g`, each with the case `c`. -/
@[step_of SetBasedNet.verifyCora]
def SetBasedNet.step_verticesCora (A : Fin P → Mat 𝕋 K k) (x r : Vector 𝕋 n) (c : ℕ)
    (Y : Zonotope (Vec 𝕋 k)) (excl : List Bool) : List (Vector 𝕋 n × ℕ) :=
  (List.finRange P).flatMap fun p =>
    if excl.getD p.val true then [] else (List.finRange K).map fun row =>
      let s : Vector 𝕋 n := Vector.ofFn fun g =>
        neg (SetBasedNet.step_signCora (dotUp (SetBasedNet.step_genCora Y g.val) (A p row)))
      (Vector.ofFn fun j => addUp (x.get j)
        (sumUp fun g : Fin n => mulUp (s.get g) (if g = j then r.get g else zero)), c)

/-- The loss of the point `x` of case `c`: the least over the case's polytopes of their largest
row `A_k y - b_k`, `y = Φ x` (`none`: no polytope). -/
@[step_of SetBasedNet.verifyCora]
def SetBasedNet.step_lossCora (Φ : Vec 𝕋 n → Vec 𝕋 k) (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K)
    (pc : Fin P → ℕ) (x : Vector 𝕋 n) (c : ℕ) : Option 𝕋 :=
  let y : Vector 𝕋 k := Vector.ofFn (Φ fun j => x.get j)
  SetBasedNet.step_leastCora ((List.finRange P).filterMap fun p =>
    if pc p == c then SetBasedNet.step_largestCora ((List.finRange K).map fun r =>
      subUp (dotUp (fun j => y.get j) (A p r)) (b p r)) else none)

/-- CORA.cpp's default confirm: the point rounded to binary32 lies in a case's box and its output
`Φ x` in a polytope of that case, each row summed from the left. -/
@[step_of SetBasedNet.verifyCora]
def SetBasedNet.step_confirmCora (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : 𝕋 → 𝕋) (lo hi : List (Vec 𝕋 n))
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
@[step_of SetBasedNet.verifyCora]
def SetBasedNet.step_checkCora (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : 𝕋 → 𝕋) (lo hi : List (Vec 𝕋 n))
    (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ) (m : ℕ)
    (pts : List (Vector 𝕋 n × ℕ)) : Option (Vec 𝕋 n × Vec 𝕋 k) :=
  let zeroV : Vec 𝕋 n := fun _ => zero
  let clamped := pts.map fun (x, c) =>
    let l := lo.getD c zeroV
    let u := hi.getD c zeroV
    (Vector.ofFn fun j =>
      let a := if ltStrict (l j) (x.get j) then x.get j else l j
      if ltStrict a (u j) then a else u j, c)
  let scored := clamped.filterMap fun (x, c) => match SetBasedNet.step_lossCora Φ A b pc x c with
    | some v => if le v zero then some (x, v) else none
    | none => none
  let ranked := (scored.mergeSort fun s t => le s.2 t.2).take m
  ranked.findSome? fun (x, _) => SetBasedNet.step_confirmCora Φ round32 lo hi A b pc x

/-- The held F-radius gradient of the input generators of `Y` (`exact_backprop` false): the
squared length of generator `g` over `r_g ‖G_y‖_F`, zero where `r_g` is zero. -/
@[step_of SetBasedNet.verifyCora]
def SetBasedNet.step_gradientCora (o : SetBasedNet.VerifyOptions 𝕋) (Y : Zonotope (Vec 𝕋 k))
    (r : Vector 𝕋 n) : Vector 𝕋 n :=
  let rows : Vector 𝕋 Y.h := Vector.ofFn fun g => sumUp fun j => mulUp (Y.G g j) (Y.G g j)
  let frad := sqrtUp 64 (addUp (sumUp fun g => rows.get g) o.smoothing)
  Vector.ofFn fun g =>
    if SetBasedNet.step_eqCora (r.get g) zero then zero else
      if h : g.val < Y.h then divUp (rows.get ⟨g.val, h⟩) (mulUp (r.get g) frad) else zero

/-- The input factors split, best first: the first `min dims n` by the input radius
`((x + r) - (x - r)) / 2` or by `(|∇| + offset) r`, ties in index order. -/
@[step_of SetBasedNet.verifyCora]
def SetBasedNet.step_topCora (o : SetBasedNet.VerifyOptions 𝕋) (Y : Zonotope (Vec 𝕋 k))
    (x r : Vector 𝕋 n) : List (Fin n) :=
  let grad := SetBasedNet.step_gradientCora o Y r
  let score : Vector 𝕋 n := Vector.ofFn fun j =>
    if o.gradient then mulUp (addUp (absolute (grad.get j)) o.offset) (r.get j)
    else half (subUp (addUp (x.get j) (r.get j)) (subUp (x.get j) (r.get j)))
  ((List.finRange n).mergeSort fun i j => le (score.get j) (score.get i)).take (min o.dims n)

/-- The rows and offsets of combination `t` of the pieces of the factors `top` (`q` columns):
per split its lower row `-e_g ≤ -cut` and its upper row `e_g ≤ cut`, zero where the piece is the
first or the last. -/
@[step_of SetBasedNet.verifyCora]
def SetBasedNet.step_pieceRowsCora (q : ℕ) (cuts : List 𝕋) (top : List (Fin n)) (t : List ℕ) :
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
@[step_of SetBasedNet.verifyCora]
def SetBasedNet.step_digitsCora (m s h : ℕ) : List ℕ :=
  ((List.range s).foldl (fun (acc, rest) _ => ((rest % m) :: acc, rest / m)) ([], h)).1

/-- The factor box of a child: per polytope of `members` the passes of [1, Prop. 3] on the rows
of its unsafe outputs `A_k G_y β ≤ b_k - A_k c_y + margin` above the child's rows `C β ≤ d`,
the hull over the polytopes not crossed; `none` when all are. -/
@[step_of SetBasedNet.verifyCora]
def SetBasedNet.step_boundsCora (o : SetBasedNet.VerifyOptions 𝕋) (A : Fin P → Mat 𝕋 K k)
    (b : Fin P → Vec 𝕋 K) (Y : Zonotope (Vec 𝕋 k)) (C : Array (Array 𝕋)) (d : Array 𝕋)
    (members : List (Fin P)) : Option (Vector 𝕋 Y.h × Vector 𝕋 Y.h) :=
  let boxes := members.filterMap fun p =>
    let rowsA : Array (Array 𝕋) :=
      Array.ofFn fun r : Fin K => Array.ofFn fun g : Fin Y.h => dotUp (A p r) (Y.G g)
    let rows := rowsA ++ C
    let dA : Array 𝕋 := Array.ofFn fun r : Fin K =>
      addUp (subUp (b p r) (dotUp (A p r) Y.c)) o.margin
    let offs := dA ++ d
    let M : Mat 𝕋 (K + C.size) Y.h := fun i g => (rows.getD i.val #[]).getD g.val zero
    let I := ConZonotope.fourierMotzkinIter M (fun i => offs.getD i.val zero) o.passes
    let J : Vector 𝕋 Y.h × Vector 𝕋 Y.h := (Vector.ofFn I.inf, Vector.ofFn I.sup)
    if (List.finRange Y.h).any fun g => ltStrict (J.2.get g) (J.1.get g) then none else some J
  match boxes with
  | [] => none
  | _ => some (Vector.ofFn fun g => (SetBasedNet.step_leastCora (boxes.map (·.1.get g))).getD zero,
      Vector.ofFn fun g => (SetBasedNet.step_largestCora (boxes.map (·.2.get g))).getD zero)

/-- The passes `it, it + 1, …` of [1, Prop. 2] on a child: its input set `(cx, Gx)`, output `Y`
and rows `C β ≤ d`; the input set at the end, `true` when the child is empty. -/
@[step_of SetBasedNet.verifyCora]
def SetBasedNet.step_refineCora (o : SetBasedNet.VerifyOptions 𝕋) (enclose : Zonotope (Vec 𝕋 n) →
    Zonotope (Vec 𝕋 k)) (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (members : List (Fin P)) :
    ℕ → ℕ → Vector 𝕋 n → Vector (Vector 𝕋 n) n → Array (Array 𝕋) → Array 𝕋 → Zonotope (Vec 𝕋 k) →
      Vector 𝕋 n × Vector (Vector 𝕋 n) n × Bool
  | 0, _, cx, Gx, _, _, _ => (cx, Gx, false)
  | fuel + 1, it, cx, Gx, C, d, Y =>
    if o.refineIter ≤ it then (cx, Gx, false) else
    -- the factor box of the child, the hull over its polytopes
    match SetBasedNet.step_boundsCora o A b Y C d members with
    | none => (cx, Gx, true)
    | some (bl, bu) =>
      let bc : Vector 𝕋 Y.h := Vector.ofFn fun g => half (addUp (bu.get g) (bl.get g))
      let br : Vector 𝕋 Y.h := Vector.ofFn fun g => half (subUp (bu.get g) (bl.get g))
      let ix (v : Vector 𝕋 Y.h) (g : ℕ) : 𝕋 := if h : g < Y.h then v.get ⟨g, h⟩ else zero
      -- the input set rescaled to the box, `c_x + G_x β_c`, `G_x Diag(β_r)`
      let cx' : Vector 𝕋 n := Vector.ofFn fun j =>
        addUp (cx.get j) (sumUp fun g : Fin n => mulUp (ix bc g.val) ((Gx.get g).get j))
      let Gx' : Vector (Vector 𝕋 n) n :=
        Vector.ofFn fun g => (Gx.get g).map fun v => mulUp v (ix br g.val)
      -- the rows to the new box, `d - C β_c`, `C Diag(β_r)`; once the input factors only
      let d' : Array 𝕋 := (C.zip d).map fun (row, e) =>
        subUp e (sumUp fun g : Fin Y.h => mulUp (row.getD g.val zero) (bc.get g))
      let C' : Array (Array 𝕋) := C.map fun row => row.mapIdx fun g v => mulUp v (ix br g)
      let project := it = 1 && o.project && n < Y.h
      let d'' : Array 𝕋 := if project then (C'.zip d').map fun (row, e) =>
          addUp e (sumUp fun g : Fin (Y.h - n) => absolute (row.getD (n + g.val) zero)) else d'
      let C'' : Array (Array 𝕋) :=
        if project then C'.map fun row => row.mapIdx fun g v => if g < n then v else zero else C'
      -- the last pass, or a box that did not move (by at most `minMove`)
      let still := (List.range n).all fun g =>
        if ltStrict zero o.minMove then
          le (absolute (ix bc g)) o.minMove && le (subUp one o.minMove) (ix br g)
        else SetBasedNet.step_eqCora (ix bc g) zero && SetBasedNet.step_eqCora (ix br g) one
      if o.refineIter ≤ it + 1 || still then (cx', Gx', false) else
      let X : Zonotope (Vec 𝕋 n) := ⟨n, fun j => cx'.get j, fun g j => (Gx'.get g).get j,
        ⟨fun _ => zero, fun _ => zero⟩⟩
      SetBasedNet.step_refineCora o enclose A b members fuel (it + 1) cx' Gx' C'' d''
        (enclose X).materialise

/-- The children of an open set `(x, r)` of case `c`: every combination of the pieces of its
best input factors, refined, as boxes `(center, radius, case)`; `none` for an empty child. -/
@[step_of SetBasedNet.verifyCora]
def SetBasedNet.step_childrenCora (o : SetBasedNet.VerifyOptions 𝕋) (enclose : Zonotope (Vec 𝕋 n) →
    Zonotope (Vec 𝕋 k)) (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K)
    (x r : Vector 𝕋 n) (c : ℕ) (Y : Zonotope (Vec 𝕋 k)) (excl : List Bool) :
    List (Option (Vector 𝕋 n × Vector 𝕋 n × ℕ)) :=
  -- the factors split and the cuts `-1 + i (2 / pieces)` of `[-1, 1]`
  let split := 1 < o.pieces && 0 < o.dims
  let top := if split then SetBasedNet.step_topCora o Y x r else []
  let cuts : List 𝕋 := (List.range (o.pieces - 1)).map fun i =>
    addUp (neg one) (mulUp (SetBasedNet.step_natCora (i + 1))
      (divUp (SetBasedNet.step_natCora 2) (SetBasedNet.step_natCora o.pieces)))
  let members := (List.finRange P).filter fun p => !excl.getD p.val true
  let Gx : Vector (Vector 𝕋 n) n :=
    Vector.ofFn fun g => Vector.ofFn fun j => if g = j then r.get g else zero
  -- every combination of the pieces, refined, then its box
  (List.range (o.pieces ^ top.length)).map fun h =>
    let t := SetBasedNet.step_digitsCora o.pieces top.length h
    let (C, d) := SetBasedNet.step_pieceRowsCora Y.h cuts top t
    let (cx, G, empty) :=
      SetBasedNet.step_refineCora o enclose A b members o.refineIter 1 x Gx C d Y
    let rad : Vector 𝕋 n :=
      Vector.ofFn fun j => sumUp fun g : Fin n => absolute ((G.get g).get j)
    let l : Vector 𝕋 n := Vector.ofFn fun j => subUp (cx.get j) (rad.get j)
    let u : Vector 𝕋 n := Vector.ofFn fun j => addUp (cx.get j) (rad.get j)
    if empty || (List.finRange n).any (fun j => ltStrict (u.get j) (l.get j)) then none else
      some (Vector.ofFn fun j => half (addUp (u.get j) (l.get j)),
        Vector.ofFn fun j => half (subUp (u.get j) (l.get j)), c)


/-- One batch of [1, Alg. 1]: the check (l. 6-8), the falsification (l. 10-13), the split and
the refinement (l. 15-17); the confirmed point, or the children, with the batch's sets and lower
bounds and its counts (verified by the check, empty, point children, refined). -/
@[step_of SetBasedNet.verifyCora]
def SetBasedNet.step_batchCora (enclose : Zonotope (Vec 𝕋 n) → Zonotope (Vec 𝕋 k))
    (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : 𝕋 → 𝕋) (lo hi : List (Vec 𝕋 n))
    (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ)
    (o : SetBasedNet.VerifyOptions 𝕋) (batch : List (Vector 𝕋 n × Vector 𝕋 n × ℕ)) :
    Option (Vec 𝕋 n × Vec 𝕋 k) × List (Vector 𝕋 n × Vector 𝕋 n × ℕ) ×
      List (Vector 𝕋 n × Vector 𝕋 n × ℕ × Array 𝕋 × List (Array 𝕋)) × ℕ × ℕ × ℕ × ℕ :=
  let check := SetBasedNet.step_checkCora Φ round32 lo hi A b pc o.maxCandidates
  -- 6. `Y_i ← enclose(Φ, X_i)`
  let Ys := batch.map fun (x, r, _) => (enclose (SetBasedNet.step_inputCora x r)).materialise
  -- 7. the lower bounds of the rows, and the polytopes each set excludes (8)
  let lowers := Ys.map (SetBasedNet.step_lowerCora A b)
  let sets := (batch.zip (Ys.zip lowers)).map fun ((x, r, c), Y, lw) =>
    (x, r, c, Y, SetBasedNet.step_excludedCora K o.margin pc lw c)
  let trace := (batch.zip lowers).map fun ((x, r, c), lw) => (x, r, c, lw, [])
  let opened := sets.filter fun (_, _, _, _, e) => e.any (!·)
  -- 10-13. the candidates of the open sets, `FALSIFIED(x̃)` if one is confirmed
  let cands := opened.flatMap fun (x, r, c, Y, e) =>
    if o.zonotack then SetBasedNet.step_verticesCora A x r c Y e else [(x, c)]
  match (if opened.isEmpty then none else check cands) with
  | some f => (some f, [], trace, batch.length - opened.length, 0, 0, 0)
  | none =>
    -- 15-16. the children of the open sets, refined
    let kids := opened.flatMap fun (x, r, c, Y, e) =>
      SetBasedNet.step_childrenCora o enclose A b x r c Y e
    let live := kids.filterMap id
    let points := live.filter fun (_, r, _) => r.toList.all fun v => SetBasedNet.step_eqCora v zero
    let rest := live.filter fun (_, r, _) => !r.toList.all fun v => SetBasedNet.step_eqCora v zero
    match (if points.isEmpty then none else check (points.map fun (x, _, c) => (x, c))) with
    | some f => (some f, [], trace, batch.length - opened.length, kids.length - live.length, 0,
        kids.length)
    | none => (none, rest, trace, batch.length - opened.length, kids.length - live.length,
        points.length, kids.length)

/-- The branch and bound from the queue `Q` (l. 5-22), at most `fuel` batches: the run, its
batches and counts, `verified` when the queue ran empty. -/
@[step_of SetBasedNet.verifyCora]
def SetBasedNet.step_branchCora (enclose : Zonotope (Vec 𝕋 n) → Zonotope (Vec 𝕋 k))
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
      SetBasedNet.step_batchCora enclose Φ round32 lo hi A b pc o batch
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
      SetBasedNet.step_branchCora enclose Φ round32 lo hi A b pc o
        { run' with queuePeak := max run'.queuePeak Q'.length } fuel Q'

/-- The attack `"zonotack"`: the vertices (9) of the root boxes, unrefined, checked once. -/
@[step_of SetBasedNet.verifyCora]
def SetBasedNet.step_attackCora (enclose : Zonotope (Vec 𝕋 n) → Zonotope (Vec 𝕋 k))
    (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : 𝕋 → 𝕋) (lo hi : List (Vec 𝕋 n))
    (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ)
    (o : SetBasedNet.VerifyOptions 𝕋) (roots : List (Vector 𝕋 n × Vector 𝕋 n × ℕ)) :
    Option (Vec 𝕋 n × Vec 𝕋 k) :=
  SetBasedNet.step_checkCora Φ round32 lo hi A b pc o.maxCandidates (roots.flatMap fun (x, r, c) =>
    let Y := (enclose (SetBasedNet.step_inputCora x r)).materialise
    let excl := SetBasedNet.step_excludedCora K o.margin pc (SetBasedNet.step_lowerCora A b Y) c
    SetBasedNet.step_verticesCora A x r c Y excl)

/-- [1, Alg. 1] in CORA.cpp's order, with `verify.cpp`'s attack around it, every operation rounded
as at round-to-nearest: up, the error box of `enclose` unread. -/
def SetBasedNet.verifyCora (enclose : Zonotope (Vec 𝕋 n) → Zonotope (Vec 𝕋 k))
    (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : 𝕋 → 𝕋) (lo hi : List (Vec 𝕋 n))
    (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ)
    (o : SetBasedNet.VerifyOptions 𝕋) : SetBasedNet.VerifyRun 𝕋 n k :=
  -- 1. the root boxes, `((lo + hi) / 2, (hi - lo) / 2)`, case by case: the queue `Q`
  let roots := ((lo.zip hi).zipIdx).map fun ((l, u), c) =>
    (Vector.ofFn fun j => half (addUp (l j) (u j)),
      Vector.ofFn fun j => half (subUp (u j) (l j)), c)
  let empty : SetBasedNet.VerifyRun 𝕋 n k := ⟨none, false, [], 0, 0, 0, 0, 0, 0, roots.length⟩
  let branch (fuel : ℕ) (run : SetBasedNet.VerifyRun 𝕋 n k) :=
    SetBasedNet.step_branchCora enclose Φ round32 lo hi A b pc o
      { run with iterations := 0, queuePeak := roots.length } fuel roots
  let attack := SetBasedNet.step_attackCora enclose Φ round32 lo hi A b pc o roots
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


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- An entry of a vector built entry by entry. -/
private theorem SetBasedNet.aux_get_ofFn {α : Type} {m : ℕ} (f : Fin m → α) (j : Fin m) :
    (Vector.ofFn f).get j = f j := by
  rw [Vector.get]
  simp

private theorem SetBasedNet.aux_verified_of_lower
    (enclose : Zonotope (Vec 𝕋 n) → Zonotope (Vec 𝕋 k))
    (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : 𝕋 → 𝕋) (l u : Vec 𝕋 n) (A : Fin 1 → Mat 𝕋 1 k)
    (b : Fin 1 → Vec 𝕋 1) (pc : Fin 1 → ℕ) (o : SetBasedNet.VerifyOptions 𝕋)
    (ho : o.attackFirst = false) (hbatch : 1 ≤ o.batch) (hiter : 1 ≤ o.maxIter)
    (hlow : let Y := enclose ⟨n, fun j => half (addUp (l j) (u j)),
        fun g j => if g = j then half (subUp (u g) (l g)) else zero,
        ⟨fun _ => zero, fun _ => zero⟩⟩
      ltStrict o.margin (subUp (subUp (dotUp Y.c (A 0 0))
        (sumUp fun g : Fin Y.h => absolute (dotUp (Y.G g) (A 0 0)))) (b 0 0)) =
          true) : -- --- CONCL ---
    (SetBasedNet.verifyCora enclose Φ round32 [l] [u] A b pc o).verified = true ∧
      (SetBasedNet.verifyCora enclose Φ round32 [l] [u] A b pc o).falsified =
        none := by -- --- PROOF ---
  -- the root `(x, r)`, its input zonotope, and the check (8) excluding its polytope
  obtain ⟨x, hx⟩ : ∃ x : Vector 𝕋 n, x = Vector.ofFn fun j => half (addUp (l j) (u j)) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : Vector 𝕋 n, r = Vector.ofFn fun j => half (subUp (u j) (l j)) := ⟨_, rfl⟩
  have hin : SetBasedNet.step_inputCora x r = ⟨n, fun j => half (addUp (l j) (u j)),
      fun g j => if g = j then half (subUp (u g) (l g)) else zero,
      ⟨fun _ => zero, fun _ => zero⟩⟩ := by
    simp only [SetBasedNet.step_inputCora, hx, hr, SetBasedNet.aux_get_ofFn]
  have hex : SetBasedNet.step_excludedCora 1 o.margin pc
      (SetBasedNet.step_lowerCora A b (enclose (SetBasedNet.step_inputCora x r))) 0 = [true] := by
    rw [hin]
    simp only [SetBasedNet.step_excludedCora, SetBasedNet.step_lowerCora]
    simp [List.finRange_succ, hlow]
  -- the first batch opens nothing, so its queue runs empty: `VERIFIED`, no point
  have hbat : (SetBasedNet.step_batchCora enclose Φ round32 [l] [u] A b pc o [(x, r, 0)]).1 = none ∧
      (SetBasedNet.step_batchCora enclose Φ round32 [l] [u] A b pc o [(x, r, 0)]).2.1 = [] := by
    simp [SetBasedNet.step_batchCora, hex]
  have hB : ∀ R : SetBasedNet.VerifyRun 𝕋 n k, R.falsified = none →
      (SetBasedNet.step_branchCora enclose Φ round32 [l] [u] A b pc o R (o.maxIter - 1 + 1)
        [(x, r, 0)]).verified = true ∧
      (SetBasedNet.step_branchCora enclose Φ round32 [l] [u] A b pc o R (o.maxIter - 1 + 1)
        [(x, r, 0)]).falsified = none := by
    intro R hR
    rw [SetBasedNet.step_branchCora]
    · simp [hbat, Nat.min_eq_right hbatch, SetBasedNet.step_branchCora, hR]
    · simp
  -- no attack first: the run is the branch and bound's, decided
  have hm : o.maxIter = (o.maxIter - 1) + 1 := by omega
  unfold SetBasedNet.verifyCora
  simp only [ho, Bool.false_and, Bool.false_eq_true, if_false, List.zip_cons_cons,
    List.zip_nil_right, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil,
    Bool.false_or, Option.isSome_none]
  rw [hm, ← hx, ← hr]
  split
  · exact hB _ rfl
  · rename_i hc
    exact (hc (by simp only [Bool.or_eq_true]; exact Or.inl (hB _ rfl).1)).elim

/-- `m · 2^e` at two bits. -/
private abbrev aux_dy (m e : ℤ) : Dyadic 2 := ⟨m, e⟩

/-- One batch, two passes, no attack: the options of the run. -/
private def aux_opts : SetBasedNet.VerifyOptions (Dyadic 2) :=
  { batch := 1, maxIter := 2, halfHalf := false, append := true, zonotack := true,
    attackFirst := false, rootCheckFirst := false, maxCandidates := 1, pieces := 2, dims := 1,
    gradient := false, refineIter := 1, minMove := zero, passes := 1, margin := zero,
    project := false, smoothing := zero, offset := zero, rowSum := false }

-- the strict test adds `2⁻⁶⁴`, sixty-four halvings deep, which `rfl` evaluates
set_option maxRecDepth 4096 in
/-- The run reports `VERIFIED` and no point: the root's lower bound `3/2` is above the margin. -/
private theorem aux_run_verified : -- --- CONCL ---
    (SetBasedNet.verifyCora (fun Z => Z) (fun x => x) id [fun _ : Fin 1 => aux_dy 1 0]
        [fun _ => aux_dy 1 1] (fun _ _ _ : Fin 1 => aux_dy 3 (-1)) (fun _ _ => aux_dy 3 (-1))
        (fun _ => 0) aux_opts).verified = true ∧
      (SetBasedNet.verifyCora (fun Z => Z) (fun x => x) id [fun _ : Fin 1 => aux_dy 1 0]
        [fun _ => aux_dy 1 1] (fun _ _ _ : Fin 1 => aux_dy 3 (-1)) (fun _ _ => aux_dy 3 (-1))
        (fun _ => 0) aux_opts).falsified = none := by -- --- PROOF ---
  exact SetBasedNet.aux_verified_of_lower _ _ _ _ _ _ _ _ _ rfl le_rfl one_le_two rfl


-- =======================================  MAIN THEOREM  ======================================= --

theorem SetBasedNet.verifyCora_counterexample : -- --- CONCL ---
    ∃ (enclose : Zonotope (Vec (Dyadic 2) 1) → Zonotope (Vec (Dyadic 2) 1))
      (Φ : Vec (Dyadic 2) 1 → Vec (Dyadic 2) 1) (round32 : Dyadic 2 → Dyadic 2)
      (l u : Vec (Dyadic 2) 1) (A : Fin 1 → Mat (Dyadic 2) 1 1) (b : Fin 1 → Vec (Dyadic 2) 1)
      (pc : Fin 1 → ℕ) (o : SetBasedNet.VerifyOptions (Dyadic 2)),
      enclose = id ∧ Φ = id ∧ toReal (o.margin) = 0 ∧
      (SetBasedNet.verifyCora enclose Φ round32 [l] [u] A b pc o).verified = true ∧
      (SetBasedNet.verifyCora enclose Φ round32 [l] [u] A b pc o).falsified = none ∧
      ∃ x : Vec ℝ 1, (toReal (l 0) ≤ x 0 ∧ x 0 ≤ toReal (u 0)) ∧ pc 0 = 0 ∧
        toReal (A 0 0 0) * x 0 ≤ toReal (b 0 0) := by -- --- PROOF ---
  refine ⟨fun Z => Z, fun x => x, id, fun _ => aux_dy 1 0, fun _ => aux_dy 1 1,
    fun _ _ _ => aux_dy 3 (-1), fun _ _ => aux_dy 3 (-1), fun _ => 0, aux_opts, rfl, rfl, ?_,
    aux_run_verified.1, aux_run_verified.2, fun _ => 1, ?_, rfl, ?_⟩
  · exact toReal_zero
  · change (Dyadic.toReal (aux_dy 1 0) ≤ 1 ∧ 1 ≤ Dyadic.toReal (aux_dy 1 1))
    simp only [Dyadic.toReal_def]
    norm_num
  · change Dyadic.toReal (aux_dy 3 (-1)) * 1 ≤ Dyadic.toReal (aux_dy 3 (-1))
    simp

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
