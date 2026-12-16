module

public import CORALean.ContDynamics.NonlinearSys.Definitions.PolyOpsAdaptive
public import CORALean.ContSet.Conversion.Float.Operations.PolyZonotope_to_ZonotopeFold
public import CORALean.ContSet.Conversion.Float.Operations.Zonotope_to_Interval
public import CORALean.ContSet.PolyZonotope.Float.Operations.Construct
public import CORALean.Global.Float.RatUp
public import CORALean.Global.Float.Sqrt

@[expose] public section

/-!
# CORA.cpp's reductions and sums of polynomial zonotopes for poly-adaptive

CORA.cpp's `priv_poly_ops` (CORA's `priv_reduceAdaptive.m` and the operations `reach_adaptive` at
`'poly'` calls), every operation in its order, so that a call at the round-to-nearest scalar is
CORA.cpp's on its lean backend bit for bit. The adaptive reduction ranks the generators by their
metric (the 1-norm, less the largest entry for an independent one) and boxes the longest prefix of
the ranking whose cumulative box distance stays within `diagpercent / 2` of the norm of the box;
the reduction of the dependent generators keeps the `order n` longest; the sums, the hull, the map
by an interval matrix, the restructuring and the volume ratio follow CORA.cpp's loops. Sums add
from the last term to the first; a norm is the root of the sum of squares.

## Inputs
* `p` – Newton steps of a square root (unused at `nearest`)
* `order` – the order of the classes of equal columns of CORA.cpp's constructor
* `call` – the operation and its arguments

## Output
* the set, the vector or the truth value of the operation
-/

-- Authors:       Claude Opus 5.5
-- Written:       16-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

namespace NonlinearSys.PolyOpsAdaptive

/-- `0.5`. -/
@[step_of NonlinearSys.polyOpsAdaptiveFloat]
def step_halfFloat : 𝕋 := ratUp ((1 : ℚ) / 2)

/-- Entry `i` of row `l`, zero outside. -/
@[step_of NonlinearSys.polyOpsAdaptiveFloat]
def step_atFloat (M : Array (Array 𝕋)) (l i : ℕ) : 𝕋 := (M.getD l #[]).getD i zero

/-- `priv_sum_up`: the terms added from the last to the first, from 0. -/
@[step_of NonlinearSys.polyOpsAdaptiveFloat]
def step_sumFloat (v : List 𝕋) : 𝕋 := v.foldr (fun x s => addUp x s) zero

/-- `priv_norm_up`: the root of the sum of squares, added from the last to the first. -/
@[step_of NonlinearSys.polyOpsAdaptiveFloat]
def step_normFloat (p : ℕ) (v : List 𝕋) : 𝕋 :=
  sqrtUp p (v.foldr (fun x s => addUp (mulUp (absolute x) (absolute x)) s) zero)

/-- Whether a value is NaN. -/
@[step_of NonlinearSys.polyOpsAdaptiveFloat]
def step_isNaNFloat (x : 𝕋) : Bool := !le x x

/-- `aux_mul`: `a * b`, a NaN corner (`0 * Inf`) taken as 0. -/
@[step_of NonlinearSys.polyOpsAdaptiveFloat]
def step_mulFloat (a b : 𝕋) : 𝕋 := let r := mulUp a b; if step_isNaNFloat r then zero else r

/-- `std::min` and `std::max`: the first unless the second is strictly beyond it. -/
@[step_of NonlinearSys.polyOpsAdaptiveFloat]
def step_minFloat (a b : 𝕋) : 𝕋 := if ltStrict b a then b else a

@[step_of NonlinearSys.polyOpsAdaptiveFloat, inherit_doc step_minFloat]
def step_maxFloat (a b : 𝕋) : 𝕋 := if ltStrict a b then b else a

/-- The indices `0 .. m-1` in the stable order of the keys (MATLAB's `sort`), the smaller first,
or the larger first if `descending`. -/
@[step_of NonlinearSys.polyOpsAdaptiveFloat]
def step_rankFloat (key : Array 𝕋) (descending : Bool) : List ℕ :=
  (List.range key.size).mergeSort fun a b =>
    if descending then !ltStrict (key.getD a zero) (key.getD b zero)
    else !ltStrict (key.getD b zero) (key.getD a zero)

/-- Whether the dependent generators have only even exponents (a constant one included). -/
@[step_of NonlinearSys.polyOpsAdaptiveFloat]
def step_halfsFloat (Z : NonlinearSys.PolyRaw 𝕋) : Array Bool :=
  Z.E.map fun col => col.all (· % 2 == 0)

/-- `aux_mag`: the magnitude of entry `i` of the dependent generator `j`, at half if even. -/
@[step_of NonlinearSys.polyOpsAdaptiveFloat]
def step_magFloat (Z : NonlinearSys.PolyRaw 𝕋) (halfs : Array Bool) (i j : ℕ) : 𝕋 :=
  let g := step_atFloat Z.G j i
  absolute (if halfs.getD j false then mulUp step_halfFloat g else g)

/-- `aux_metrics`: the 1-norm of each dependent generator, the 1-norm less the largest entry of
each independent one. -/
@[step_of NonlinearSys.polyOpsAdaptiveFloat]
def step_metricsFloat (Z : NonlinearSys.PolyRaw 𝕋) (halfs : Array Bool) : Array 𝕋 × Array 𝕋 :=
  let n := Z.c.size
  let dep := (Array.range Z.G.size).map fun j =>
    step_sumFloat ((List.range n).map fun i => step_magFloat Z halfs i j)
  let ind := (Array.range Z.GI.size).map fun j =>
    let s := step_sumFloat ((List.range n).map fun i => absolute (step_atFloat Z.GI j i))
    let largest := (List.range n).tail.foldl (fun m i => step_maxFloat m
      (absolute (step_atFloat Z.GI j i))) (absolute (step_atFloat Z.GI j 0))
    subUp s largest
  (dep, ind)

/-- `aux_allowed_distance`: the share `diagpercent / 2` of the norm of the box of the set. -/
@[step_of NonlinearSys.polyOpsAdaptiveFloat]
def step_allowedFloat (p : ℕ) (Z : NonlinearSys.PolyRaw 𝕋) (halfs : Array Bool)
    (diagpercent : 𝕋) : 𝕋 :=
  let box := (List.range Z.c.size).map fun i =>
    addUp (step_sumFloat ((List.range Z.G.size).map fun j => step_magFloat Z halfs i j))
      (step_sumFloat ((List.range Z.GI.size).map fun j => absolute (step_atFloat Z.GI j i)))
  mulUp (mulUp diagpercent step_halfFloat) (step_normFloat p box)

/-- `aux_boxed_prefix`: which generators are boxed (the dependent ones, then the independent
ones), the longest prefix of the merged rankings whose cumulative distance stays within `dhMax`. -/
@[step_of NonlinearSys.polyOpsAdaptiveFloat]
def step_boxedFloat (p : ℕ) (Z : NonlinearSys.PolyRaw 𝕋) (mDep mInd : Array 𝕋) (dhMax : 𝕋) :
    Array Bool := Id.run do
  let n := Z.c.size
  let h := mDep.size
  let mut dep := step_rankFloat mDep false
  let mut ind := step_rankFloat mInd false
  let mut boxed := Array.replicate (h + mInd.size) false
  let mut accDep := Array.replicate n (zero : 𝕋)
  let mut accInd := Array.replicate n (zero : 𝕋)
  let mut prevDep : 𝕋 := zero
  let mut prevInd : 𝕋 := zero
  let mut acc : 𝕋 := zero
  for _ in List.range (h + mInd.size) do
    -- the next of the merged rankings, a dependent generator first on a tie
    let dependent := match dep, ind with
      | _, [] => true
      | [], _ => false
      | a :: _, b :: _ => le (mDep.getD a zero) (mInd.getD b zero)
    let mut inc : 𝕋 := zero
    let mut id := 0
    if dependent then
      -- a dependent generator adds its magnitudes to the box
      let j := dep.headD 0
      dep := dep.tail
      id := j
      accDep := (Array.range n).map fun i =>
        addUp (accDep.getD i zero) (absolute (step_atFloat Z.G j i))
      let dist := mulUp step_halfFloat (step_normFloat p accDep.toList)
      inc := subUp dist prevDep
      prevDep := dist
    else
      -- an independent one adds its magnitudes, the first largest entry dropped
      let j := ind.headD 0
      ind := ind.tail
      id := h + j
      let v := (Array.range n).map fun i => absolute (step_atFloat Z.GI j i)
      let top := (List.range n).foldl (fun t i =>
        if ltStrict (v.getD t zero) (v.getD i zero) then i else t) 0
      accInd := (Array.range n).map fun i =>
        addUp (accInd.getD i zero) (if i = top then zero else v.getD i zero)
      let dist := mulUp (ratUp 2) (step_normFloat p accInd.toList)
      inc := subUp dist prevInd
      prevInd := dist
    -- the prefix ends where the cumulative distance first exceeds the bound
    acc := addUp acc inc
    if !le acc dhMax then break
    boxed := boxed.set! id true
  return boxed

/-- `aux_drop_radius`: the radius per coordinate of the dependent generators `dep` and the
independent ones `ind`, the row sums of the magnitudes. -/
@[step_of NonlinearSys.polyOpsAdaptiveFloat]
def step_dropRadiusFloat (Z : NonlinearSys.PolyRaw 𝕋) (dep ind : List ℕ) : Array 𝕋 :=
  (Array.range Z.c.size).map fun i =>
    addUp (step_sumFloat (dep.map fun l => absolute (step_atFloat Z.G l i)))
      (step_sumFloat (ind.map fun l => absolute (step_atFloat Z.GI l i)))

/-- `aux_reduce_by`: the dependent generators `keep` and the independent ones `keepI` stay, one
more independent generator per coordinate of the radius `drop`; unused factors go. -/
@[step_of NonlinearSys.polyOpsAdaptiveFloat]
def step_reduceByFloat (Z : NonlinearSys.PolyRaw 𝕋) (keep keepI : List ℕ) (drop : Array 𝕋) :
    NonlinearSys.PolyRaw 𝕋 :=
  let n := Z.c.size
  let box := (Array.range n).map fun i =>
    (Array.range n).map fun k => if k = i then drop.getD i zero else zero
  let used := (List.range Z.id.size).filter fun k =>
    keep.any fun l => (Z.E.getD l #[]).getD k 0 != 0
  { c := Z.c, G := keep.toArray.map fun l => Z.G.getD l #[]
    GI := keepI.toArray.map (fun l => Z.GI.getD l #[]) ++ box
    E := keep.toArray.map fun l => used.toArray.map fun k => (Z.E.getD l #[]).getD k 0
    id := used.toArray.map fun k => Z.id.getD k 0 }

/-- `compact_gens`: the generators of equal exponent columns added (each class at its first
column, its members from the last to the first); the set as it is if no two columns are equal. -/
@[step_of NonlinearSys.polyOpsAdaptiveFloat]
def step_compactFloat (Z : NonlinearSys.PolyRaw 𝕋) : NonlinearSys.PolyRaw 𝕋 :=
  let h := Z.E.size
  let rep := (Array.range h).map fun j => ((List.range j).find? fun l => Z.E[l]! == Z.E[j]!).getD j
  let kept := (List.range h).filter fun j => rep.getD j j = j
  if kept.length = h then Z
  else
    let n := Z.c.size
    let G := kept.toArray.map fun t =>
      let members := (List.range h).filter fun l => rep.getD l l = t
      (Array.range n).map fun i => step_sumFloat (members.map fun m => step_atFloat Z.G m i)
    { Z with G, E := kept.toArray.map fun t => Z.E.getD t #[] }

/-- `aux_split_by_length`: the longest `order n` dependent generators, in the order of their
length, and the others. -/
@[step_of NonlinearSys.polyOpsAdaptiveFloat]
def step_splitByLengthFloat (p : ℕ) (Z : NonlinearSys.PolyRaw 𝕋) (order : ℕ) :
    List ℕ × List ℕ :=
  let length := Z.G.map fun g => step_normFloat p g.toList
  let rank := step_rankFloat length true
  let kept := min (order * Z.c.size) rank.length
  (rank.take kept, rank.drop kept)

/-- `aux_apart`: the identifiers of `Z2` shifted above those of `Z1`, and the exponents of both
over the identifiers of both. -/
@[step_of NonlinearSys.polyOpsAdaptiveFloat]
def step_apartFloat (Z1 Z2 : NonlinearSys.PolyRaw 𝕋) :
    Array ℕ × Array (Array ℕ) × Array (Array ℕ) :=
  let shift := Z1.id.foldl max 0
  let p1 := Z1.id.size
  let p2 := Z2.id.size
  (Z1.id ++ Z2.id.map (shift + ·), Z1.E.map (· ++ Array.replicate p2 0),
    Z2.E.map (Array.replicate p1 0 ++ ·))

/-- `aux_make_dependent`: the rows `rows` dependent generators on factors of their own, then
`zeros` zero ones, each new factor with the exponent 1; no independent generators. -/
@[step_of NonlinearSys.polyOpsAdaptiveFloat]
def step_makeDependentFloat (Z : NonlinearSys.PolyRaw 𝕋) (rows : Array (Array 𝕋))
    (zeros above : ℕ) :
    NonlinearSys.PolyRaw 𝕋 :=
  let n := Z.c.size
  let k := rows.size + zeros
  let p := Z.id.size
  let fresh := max (Z.id.foldl max 0) above + 1
  let unit := (Array.range k).map fun j =>
    (Array.range (p + k)).map fun r => if r = p + j then 1 else 0
  { c := Z.c, G := Z.G ++ rows ++ Array.replicate zeros (Array.replicate n zero), GI := #[]
    E := Z.E.map (fun col => col ++ Array.replicate k 0) ++ unit
    id := Z.id ++ (Array.range k).map (fresh + ·) }

/-- The set with CORA.cpp's types: the center, the generators and the exponents as functions. -/
@[step_of NonlinearSys.polyOpsAdaptiveFloat]
def step_typedFloat (Z : NonlinearSys.PolyRaw 𝕋) : PolyZonotope (Vec 𝕋 Z.c.size) :=
  { p := Z.id.size, h := Z.G.size, q := Z.GI.size, c := fun i => Z.c.getD i zero
    G := fun l i => step_atFloat Z.G l i, E := fun k l => (Z.E.getD l #[]).getD k 0
    GI := fun l i => step_atFloat Z.GI l i, I_error := ⟨fun _ => zero, fun _ => zero⟩ }

/-- `priv_poly_radius`: half the width of the box of `zonotope(Z)`, per coordinate. -/
@[step_of NonlinearSys.polyOpsAdaptiveFloat]
def step_radiusFloat (Z : NonlinearSys.PolyRaw 𝕋) : Array 𝕋 :=
  let B := (step_typedFloat Z).zonotopeFold.interval
  Array.ofFn fun i => mulUp step_halfFloat (subUp (B.sup i) (B.inf i))

/-- `priv_volume_ratio_exceeds`: whether the box of the independent part exceeds `ratio^n` times
that of the dependent part, over the coordinates where both have width. -/
@[step_of NonlinearSys.polyOpsAdaptiveFloat]
def step_volumeRatioFloat (order : ℕ → Array (Array ℕ) → Array ℕ) (Z : NonlinearSys.PolyRaw 𝕋)
    (ratio : 𝕋) : Bool :=
  if Z.GI.size = 0 then false
  else if Z.G.size = 0 then true
  else
    -- the radius of the independent part, and of the dependent part through the constructor
    let n := Z.c.size
    let radInd := (Array.range n).map fun i =>
      step_sumFloat ((List.range Z.GI.size).map fun j => absolute (step_atFloat Z.GI j i))
    let D := (step_typedFloat { Z with GI := #[] }).construct order
    let B := D.zonotopeFold.interval
    let radDep := (Array.range n).map fun i =>
      if h : i < Z.c.size then mulUp step_halfFloat (subUp (B.sup ⟨i, h⟩) (B.inf ⟨i, h⟩))
      else zero
    -- the volumes where both have width
    let (vi, vd) := (List.range n).foldl (fun (vi, vd) i =>
      let ri := radInd.getD i zero
      let rd := radDep.getD i zero
      if ltStrict zero rd && ltStrict zero ri then (mulUp vi (addUp ri ri), mulUp vd (addUp rd rd))
      else (vi, vd)) (one, one)
    let power := (List.range n).foldl (fun x _ => mulUp x ratio) one
    !le vi (mulUp power vd)

/-- `priv_poly_lin_comb`: the hull of two sets, the rows `[G1/2; G2/2; G1/2; -G2/2; (c1-c2)/2]`,
the independent generators averaged, a fresh factor on the second block. -/
@[step_of NonlinearSys.polyOpsAdaptiveFloat]
def step_linCombFloat (Z1 Z2 : NonlinearSys.PolyRaw 𝕋) : NonlinearSys.PolyRaw 𝕋 :=
  let n := Z1.c.size
  let hlf := step_halfFloat
  let scaled := fun (G : Array (Array 𝕋)) (s : 𝕋 → 𝕋) =>
    G.map fun g => g.map fun x => s (mulUp x hlf)
  let diff := (Array.range n).map fun i => mulUp (subUp (Z1.c.getD i zero) (Z2.c.getD i zero)) hlf
  -- the independent generators: the common ones averaged and differenced, the rest as they are
  let q1 := Z1.GI.size
  let q2 := Z2.GI.size
  let GI1 := (Array.range q1).map fun l => (Array.range n).map fun i =>
    if l < q2 then mulUp (addUp (step_atFloat Z1.GI l i) (step_atFloat Z2.GI l i)) hlf
    else step_atFloat Z1.GI l i
  let GI2 := (Array.range q2).map fun l => (Array.range n).map fun i =>
    if l < q1 then mulUp (subUp (step_atFloat Z1.GI l i) (step_atFloat Z2.GI l i)) hlf
    else step_atFloat Z2.GI l i
  -- the exponents: both blocks over the factors of both sets, the fresh factor 1 on the second
  let (id, E1, E2) := step_apartFloat Z1 Z2
  let all := E1 ++ E2
  let pAll := id.size
  let E := all.map (·.push 0) ++ all.map (·.push 1) ++
    #[(Array.replicate pAll 0).push 1]
  { c := (Array.range n).map fun i => mulUp (addUp (Z1.c.getD i zero) (Z2.c.getD i zero)) hlf
    G := scaled Z1.G (·) ++ scaled Z2.G (·) ++ scaled Z1.G (·) ++ scaled Z2.G neg ++ #[diff]
    GI := GI1 ++ GI2, E, id := id.push (id.foldl max 0 + 1) }

/-- `priv_poly_interval_map`: the set mapped by `mid(M)`, the residual `M - mid(M)` times the free
box of the set added as a moved center and a diagonal of radii. -/
@[step_of NonlinearSys.polyOpsAdaptiveFloat]
def step_intervalMapFloat (lo hi : Array (Array 𝕋)) (Z : NonlinearSys.PolyRaw 𝕋) :
    NonlinearSys.PolyRaw 𝕋 :=
  let n := Z.c.size
  let m := lo.size
  let q := Z.GI.size
  -- mid(M) and the residual
  let C := (Array.range m).map fun i => (Array.range n).map fun k =>
    mulUp (addUp (step_atFloat lo i k) (step_atFloat hi i k)) step_halfFloat
  let Rlo := (Array.range m).map fun i => (Array.range n).map fun k =>
    subUp (step_atFloat lo i k) (step_atFloat C i k)
  let Rhi := (Array.range m).map fun i => (Array.range n).map fun k =>
    subUp (step_atFloat hi i k) (step_atFloat C i k)
  let dot := fun (i : ℕ) (col : ℕ → 𝕋) =>
    step_sumFloat ((List.range n).map fun k => step_mulFloat (step_atFloat C i k) (col k))
  -- the free box of the set
  let r := (Array.range n).map fun k =>
    (List.range Z.G.size).foldr (fun l s => addUp (absolute (step_atFloat Z.G l k)) s)
      (step_sumFloat ((List.range q).map fun l => absolute (step_atFloat Z.GI l k)))
  let blo := (Array.range n).map fun k => subUp (Z.c.getD k zero) (r.getD k zero)
  let bhi := (Array.range n).map fun k => addUp (Z.c.getD k zero) (r.getD k zero)
  -- per coordinate: the sums of the smallest and the largest corner products
  let sums := (Array.range m).map fun i =>
    (List.range n).foldr (fun k (sl, sh) =>
      let a := step_atFloat Rlo i k
      let b := step_atFloat Rhi i k
      let p0 := step_mulFloat a (blo.getD k zero)
      let p1 := step_mulFloat a (bhi.getD k zero)
      let p2 := step_mulFloat b (blo.getD k zero)
      let p3 := step_mulFloat b (bhi.getD k zero)
      (addUp (step_minFloat (step_minFloat p0 p1) (step_minFloat p2 p3)) sl,
        addUp (step_maxFloat (step_maxFloat p0 p1) (step_maxFloat p2 p3)) sh)) (zero, zero)
  -- the center moves to the middle of the sums, the radii go into a diagonal
  let center := sums.map fun (sl, sh) => mulUp (addUp sl sh) step_halfFloat
  let box := (Array.range m).map fun j => (Array.range m).map fun i =>
    if i = j then
      let (sl, sh) := sums.getD i (zero, zero)
      let ce := center.getD i zero
      step_maxFloat (subUp sh ce) (subUp ce sl)
    else zero
  { c := (Array.range m).map fun i => addUp (dot i fun k => Z.c.getD k zero) (center.getD i zero)
    G := (Array.range Z.G.size).map fun l => (Array.range m).map fun i =>
      dot i fun k => step_atFloat Z.G l k
    GI := (Array.range q).map (fun l => (Array.range m).map fun i =>
      dot i fun k => step_atFloat Z.GI l k) ++ box
    E := Z.E, id := Z.id }

end NonlinearSys.PolyOpsAdaptive


-- =====================================  MAIN DEFINITION  ====================================== --

/-- CORA.cpp's `priv_poly_ops`: the operation of the call on its sets. -/
def NonlinearSys.polyOpsAdaptiveFloat (p : ℕ) (order : ℕ → Array (Array ℕ) → Array ℕ)
    (call : NonlinearSys.PolyOpsCall 𝕋) : NonlinearSys.PolyOpsResult 𝕋 :=
  open NonlinearSys.PolyOpsAdaptive in
  match call with
  | .reduceAdaptive Z diagpercent =>
    -- the metrics, the allowed distance, the boxed prefix; the rest stays, the prefix is boxed
    let halfs := step_halfsFloat Z
    let (mDep, mInd) := step_metricsFloat Z halfs
    let boxed := step_boxedFloat p Z mDep mInd (step_allowedFloat p Z halfs diagpercent)
    let keep := (List.range Z.G.size).filter fun j => !boxed.getD j false
    let drop := (List.range Z.G.size).filter fun j => boxed.getD j false
    let keepI := (List.range Z.GI.size).filter fun j => !boxed.getD (Z.G.size + j) false
    let dropI := (List.range Z.GI.size).filter fun j => boxed.getD (Z.G.size + j) false
    .set (step_compactFloat (step_reduceByFloat Z keep keepI (step_dropRadiusFloat Z drop dropI)))
  | .reduceOnlyDep Z order =>
    -- few generators: the set stays; else the longest order n stay, the rest is boxed
    if Z.G.size < (order + 1) * Z.c.size then .set Z
    else
      let (keep, drop) := step_splitByLengthFloat p Z order
      .set (step_compactFloat (step_reduceByFloat Z keep (List.range Z.GI.size)
        (step_dropRadiusFloat Z drop [])))
  | .plus Z1 Z2 =>
    let (id, E1, E2) := step_apartFloat Z1 Z2
    .set { c := Z1.c.zipWith (fun a b => addUp a b) Z2.c, G := Z1.G ++ Z2.G, GI := Z1.GI ++ Z2.GI
           E := E1 ++ E2, id }
  | .plusZonotope Z c G =>
    .set { Z with c := Z.c.zipWith (fun a b => addUp a b) c, GI := Z.GI ++ G }
  | .exactPlus Z1 Z2 =>
    -- the exponents of both over the sorted union of the identifiers
    let id := ((Z1.id ++ Z2.id).toList.mergeSort (· ≤ ·)).eraseDups.toArray
    let over : NonlinearSys.PolyRaw 𝕋 → Array (Array ℕ) := fun Z => Z.E.map fun col =>
      id.map fun v => match Z.id.findIdx? (· = v) with
        | some k => col.getD k 0
        | none => 0
    .set { c := Z1.c.zipWith (fun a b => addUp a b) Z2.c, G := Z1.G ++ Z2.G, GI := Z1.GI ++ Z2.GI
           E := over Z1 ++ over Z2, id }
  | .linComb Z1 Z2 => .set (step_linCombFloat Z1 Z2)
  | .intervalMap lo hi Z => .set (step_intervalMapFloat lo hi Z)
  | .restructure Z =>
    -- the independent part boxed into one diagonal generator per coordinate, made dependent
    let radius := step_dropRadiusFloat Z [] (List.range Z.GI.size)
    let n := Z.c.size
    let diag := (Array.range n).map fun j => (Array.range n).map fun i =>
      if i = j then radius.getD i zero else zero
    .set (step_makeDependentFloat Z diag n 0)
  | .absorbIndependent Z above => .set (step_makeDependentFloat Z Z.GI Z.c.size above)
  | .radius Z => .vec (step_radiusFloat Z)
  | .volumeRatioExceeds Z ratio => .bool (step_volumeRatioFloat order Z ratio)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
