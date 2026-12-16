module

public import CORALean.ContDynamics.NonlinDASys.Definitions.LinErrorInFloat
public import CORALean.ContSet.Zonotope.Float.Operations.QuadMapTri
public import CORALean.ContSet.Zonotope.Float.Operations.ReduceGirard
public import CORALean.Global.Float.FloatOps
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `NonlinDASys.linErrorFloat`: the linearization error of CORA.cpp's DAE step, over floats

The steps of `priv_dae_lin_error` (CORA.cpp) at nearest in its order. The algebraic variables
split into `R_y,cor = -F⁻¹ (D R + g*)` and `R_y,add = -F⁻¹ (V_y + E U₀)`. A remainder joins the
boxes of `R`, `R_y` and `U₀` with the point, asks for the second derivatives there (the inputs
`hessians`, in the order asked), reduces the set of `(x, y, u)` to the error order, and maps it by
the midpoints of the derivatives (`½ quadMap · ½`), with the radii `½ |dz|ᵀ H_rad |dz|` per row.
The whole system combines `f` and `g` by `C F⁻¹` on common generators; a decomposition sums its
subsystems' parts, mapped back by their selections. The algebraic variables are
`-F⁻¹ (D R + g* + E U₀ + error of g) + y*`.

## Inputs
* `n` – the number of states
* `p` – the number of algebraic variables
* `m` – the number of inputs
* `L` – the linearization
* `R` – the set of the step
* `Vy` – the assumed error of `g`
* `U0` – the centered input set, none without inputs
* `dec` – the decomposition, none for the whole system
* `errorOrder` – the order the set of `(x, y, u)` is reduced to
* `zonotopeOrder` – the order the sets are reduced to
* `hessians` – the second derivatives at the boxes, in the order they are asked for

## Output
* the error, or none if fewer second derivatives are given than asked for
-/

-- Authors:       Claude Opus 5.5
-- Written:       16-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The entries of `v`, evaluated once (where a structure is returned: the compiler would
evaluate a table inside a function at every read). -/
@[step_of NonlinDASys.linErrorFloat]
def NonlinDASys.step_table {r : ℕ} (v : Vec 𝕋 r) : Array 𝕋 :=
  Array.ofFn v

/-- The vector of a table (not inlined, or the table would be evaluated again at every read). -/
@[step_of NonlinDASys.linErrorFloat, noinline]
def NonlinDASys.step_read {r : ℕ} (T : Array 𝕋) : Vec 𝕋 r :=
  fun i => T.getD i.val zero

/-- The matrix of a table of rows (not inlined, as `step_read`). -/
@[step_of NonlinDASys.linErrorFloat, noinline]
def NonlinDASys.step_readMat {r c : ℕ} (T : Array (Array 𝕋)) : Mat 𝕋 r c :=
  fun i j => (T.getD i.val #[]).getD j.val zero

/-- The zonotope of the center `c` and the generators `G`, as tables. -/
@[step_of NonlinDASys.linErrorFloat]
def NonlinDASys.step_zono {k : ℕ} (c : Vec 𝕋 k) (G : List (Vec 𝕋 k)) : Zonotope (Vec 𝕋 k) :=
  let rows : Array (Array 𝕋) := (G.map NonlinDASys.step_table).toArray
  let cT := NonlinDASys.step_table c
  ⟨G.length, NonlinDASys.step_read cT, fun j => NonlinDASys.step_read (rows.getD j.val #[]),
    ⟨fun _ => zero, fun _ => zero⟩⟩

/-- The generators of a zonotope as a list. -/
@[step_of NonlinDASys.linErrorFloat]
def NonlinDASys.step_gens {k : ℕ} (Z : Zonotope (Vec 𝕋 k)) : List (Vec 𝕋 k) :=
  List.ofFn Z.G

/-- `M v`, every sum nested to the right. -/
@[step_of NonlinDASys.linErrorFloat]
def NonlinDASys.step_mulVec {r k : ℕ} (M : Mat 𝕋 r k) (v : Vec 𝕋 k) : Vec 𝕋 r :=
  fun i => sumUp fun q => mulUp (M i q) (v q)

/-- The vector `v` followed by `w`. -/
@[step_of NonlinDASys.linErrorFloat]
def NonlinDASys.step_cat {a b : ℕ} (v : Vec 𝕋 a) (w : Vec 𝕋 b) : Vec 𝕋 (a + b) :=
  Fin.append v w

/-- `v + w` as a list. -/
@[step_of NonlinDASys.linErrorFloat]
def NonlinDASys.step_shift {k : ℕ} (v w : Vec 𝕋 k) : List 𝕋 :=
  List.ofFn fun i => addUp (v i) (w i)

/-- The Minkowski sum: the centers added, the generators of `Z` then of `W`. -/
@[step_of NonlinDASys.linErrorFloat]
def NonlinDASys.step_plus {k : ℕ} (Z W : Zonotope (Vec 𝕋 k)) : Zonotope (Vec 𝕋 k) :=
  NonlinDASys.step_zono (fun i => addUp (Z.c i) (W.c i))
    (NonlinDASys.step_gens Z ++ NonlinDASys.step_gens W)

/-- The zonotope moved by the point `v`. -/
@[step_of NonlinDASys.linErrorFloat]
def NonlinDASys.step_plusPoint {k : ℕ} (Z : Zonotope (Vec 𝕋 k)) (v : Vec 𝕋 k) :
    Zonotope (Vec 𝕋 k) :=
  NonlinDASys.step_zono (fun i => addUp (Z.c i) (v i)) (NonlinDASys.step_gens Z)

/-- `M Z`: the center and every generator mapped. -/
@[step_of NonlinDASys.linErrorFloat]
def NonlinDASys.step_linearMap {r k : ℕ} (M : Mat 𝕋 r k) (Z : Zonotope (Vec 𝕋 k)) :
    Zonotope (Vec 𝕋 r) :=
  NonlinDASys.step_zono (NonlinDASys.step_mulVec M Z.c)
    ((NonlinDASys.step_gens Z).map (NonlinDASys.step_mulVec M))

/-- The box of a zonotope: the center less and plus the sum of the absolute generators. -/
@[step_of NonlinDASys.linErrorFloat]
def NonlinDASys.step_box {k : ℕ} (Z : Zonotope (Vec 𝕋 k)) : Interval (Vec 𝕋 k) :=
  let r := NonlinDASys.step_table fun i => sumUp fun l => absolute (Z.G l i)
  let lo := NonlinDASys.step_table fun i => subUp (Z.c i) (r.getD i.val zero)
  let hi := NonlinDASys.step_table fun i => addUp (Z.c i) (r.getD i.val zero)
  ⟨NonlinDASys.step_read lo, NonlinDASys.step_read hi⟩

/-- The box joined with the origin. -/
@[step_of NonlinDASys.linErrorFloat]
def NonlinDASys.step_withOrigin {k : ℕ} (I : Interval (Vec 𝕋 k)) : Interval (Vec 𝕋 k) :=
  let lo := NonlinDASys.step_table fun i => minimum (I.inf i) zero
  let hi := NonlinDASys.step_table fun i => maximum (I.sup i) zero
  ⟨NonlinDASys.step_read lo, NonlinDASys.step_read hi⟩

/-- The largest absolute value of a box per coordinate. -/
@[step_of NonlinDASys.linErrorFloat]
def NonlinDASys.step_absMax {k : ℕ} (I : Interval (Vec 𝕋 k)) : Vec 𝕋 k :=
  fun i => maximum (absolute (I.inf i)) (absolute (I.sup i))

/-- The bound of a set: the largest absolute value of its box per coordinate. -/
@[step_of NonlinDASys.linErrorFloat]
def NonlinDASys.step_bound {k : ℕ} (Z : Zonotope (Vec 𝕋 k)) : Vec 𝕋 k :=
  NonlinDASys.step_read (NonlinDASys.step_table
    (NonlinDASys.step_absMax (NonlinDASys.step_box Z)))

/-- The box `[-r, r]`: the center zero, a generator along every axis. -/
@[step_of NonlinDASys.linErrorFloat]
def NonlinDASys.step_diagBox {k : ℕ} (r : Vec 𝕋 k) : Zonotope (Vec 𝕋 k) :=
  NonlinDASys.step_zono (fun _ => zero)
    ((List.finRange k).map fun a => fun i => if i = a then r a else zero)

/-- Whether a value is not zero. -/
@[step_of NonlinDASys.linErrorFloat]
def NonlinDASys.step_nonzero (x : 𝕋) : Bool :=
  !(le x zero && le zero x)

/-- The zonotope without the generators that are zero (or whose squares sum to zero). -/
@[step_of NonlinDASys.linErrorFloat]
def NonlinDASys.step_compactZeros {k : ℕ} (Z : Zonotope (Vec 𝕋 k)) : Zonotope (Vec 𝕋 k) :=
  NonlinDASys.step_zono Z.c ((NonlinDASys.step_gens Z).filter fun g =>
    (List.finRange k).any (fun i => NonlinDASys.step_nonzero (g i)) &&
      !(le (sumUp fun i => mulUp (g i) (g i)) zero))

/-- Girard's reduction to the order `o`, as tables. -/
@[step_of NonlinDASys.linErrorFloat]
def NonlinDASys.step_reduce {k : ℕ} (Z : Zonotope (Vec 𝕋 k)) (o : ℕ) : Zonotope (Vec 𝕋 k) :=
  let R := Zonotope.reduceGirard Z o
  NonlinDASys.step_zono R.c (List.ofFn R.G)

/-- The zonotope halved. -/
@[step_of NonlinDASys.linErrorFloat]
def NonlinDASys.step_half {k : ℕ} (Z : Zonotope (Vec 𝕋 k)) : Zonotope (Vec 𝕋 k) :=
  NonlinDASys.step_zono (fun i => half (Z.c i))
    ((NonlinDASys.step_gens Z).map fun g i => half (g i))

/-- CORA.cpp's quadratic map of `Z` by the matrices `Q`: an output of a zero matrix is zero; with
one nonzero output at most, one generator of the absolute row sums, else no zero generator. -/
@[step_of NonlinDASys.linErrorFloat]
def NonlinDASys.step_quadMap {k d : ℕ} (Q : Fin k → Mat 𝕋 d d) (Z : Zonotope (Vec 𝕋 d)) :
    Zonotope (Vec 𝕋 k) :=
  let used := NonlinDASys.step_table fun i =>
    if (List.finRange d).any fun a => (List.finRange d).any fun b =>
      NonlinDASys.step_nonzero (Q i a b) then (one : 𝕋) else zero
  let on : Fin k → Bool := fun i => NonlinDASys.step_nonzero (used.getD i.val zero)
  let T := Zonotope.quadMapTri Q Z
  let c : Vec 𝕋 k := fun i => if on i then T.c i else zero
  let G : List (Vec 𝕋 k) := List.ofFn fun l => fun i => if on i then T.G l i else zero
  if ((List.finRange k).filter on).length ≤ 1 then
    let rows := NonlinDASys.step_zono c G
    NonlinDASys.step_zono c [fun i => sumUp fun l => absolute (rows.G l i)]
  else NonlinDASys.step_compactZeros (NonlinDASys.step_zono c G)

/-- The rows `count` of second derivatives over `d` variables: per row the matrix of the
midpoints and `½ Σ |dz_j| rad_jk |dz_k|`. -/
@[step_of NonlinDASys.linErrorFloat]
def NonlinDASys.step_rows {d : ℕ} (H : Array (Option (𝕋 × 𝕋))) (count : ℕ) (dz : Vec 𝕋 d) :
    Array (Array (Array 𝕋) × 𝕋) :=
  Array.ofFn fun i : Fin count =>
    let entry : Fin d → Fin d → Option (𝕋 × 𝕋) := fun j k =>
      H.getD ((i.val * d + j.val) * d + k.val) none
    let M := Array.ofFn fun j : Fin d => Array.ofFn fun k : Fin d => match entry j k with
      | some (lo, hi) => half (addUp lo hi)
      | none => zero
    let q := (List.finRange d).foldl (fun q j => (List.finRange d).foldl (fun q k =>
      match entry j k with
      | some (lo, hi) => addUp q (mulUp (mulUp (dz j) (half (subUp hi lo))) (dz k))
      | none => q) q) zero
    (M, half q)

/-- The remainder of a system of `n` states, `p` algebraic variables and `m` inputs over the sets
`Rx`, `Rcor + Radd` and `Uz` relative to the point `(px, py, pu)`, with its derivatives `H`. -/
@[step_of NonlinDASys.linErrorFloat]
def NonlinDASys.step_remainder {n p m : ℕ} (px : Vec 𝕋 n) (py : Vec 𝕋 p) (pu : Vec 𝕋 m)
    (Rx : Zonotope (Vec 𝕋 n)) (Rcor Radd : Zonotope (Vec 𝕋 p)) (Uz : Option (Zonotope (Vec 𝕋 m)))
    (order : ℕ) (H : NonlinDASys.HessianIn 𝕋) : NonlinDASys.RemainderOut 𝕋 n p :=
  -- 1. the boxes joined with the point, and the box the derivatives are asked for
  let dx := NonlinDASys.step_withOrigin (NonlinDASys.step_box Rx)
  let dy := NonlinDASys.step_withOrigin (NonlinDASys.step_box (NonlinDASys.step_plus Rcor Radd))
  let du : Option (Interval (Vec 𝕋 m)) :=
    if m = 0 then none else Uz.map fun U => NonlinDASys.step_withOrigin (NonlinDASys.step_box U)
  let box : NonlinDASys.LinErrorBox 𝕋 :=
    { x := (NonlinDASys.step_shift dx.inf px, NonlinDASys.step_shift dx.sup px),
      y := (NonlinDASys.step_shift dy.inf py, NonlinDASys.step_shift dy.sup py),
      u := match du with
        | some I => (NonlinDASys.step_shift I.inf pu, NonlinDASys.step_shift I.sup pu)
        | none => (List.ofFn pu, List.ofFn pu) }
  -- 2. the set of (x, y, u): the center of the added y one more generator of y
  let added := if (List.finRange p).any fun i => NonlinDASys.step_nonzero (Radd.c i)
    then [Radd.c] else []
  let yCols := NonlinDASys.step_gens Rcor ++ added ++ NonlinDASys.step_gens Radd
  let xCols := NonlinDASys.step_gens Rx ++
    List.replicate (yCols.length - Rcor.h) (fun _ => zero : Vec 𝕋 n)
  let none' : Vec 𝕋 m := fun _ => zero
  let noneXY : Vec 𝕋 (n + p) := fun _ => zero
  let xy (gx : Vec 𝕋 n) (gy : Vec 𝕋 p) : Vec 𝕋 (n + p + m) :=
    NonlinDASys.step_cat (NonlinDASys.step_cat gx gy) none'
  let cxy : Vec 𝕋 (n + p) := NonlinDASys.step_cat Rx.c Rcor.c
  let Zxyu : Zonotope (Vec 𝕋 (n + p + m)) := match du.isSome, Uz with
    | true, some U => NonlinDASys.step_zono (NonlinDASys.step_cat cxy U.c)
        (List.zipWith xy xCols yCols ++
          (NonlinDASys.step_gens U).map fun g => NonlinDASys.step_cat noneXY g)
    | _, _ => NonlinDASys.step_zono (NonlinDASys.step_cat cxy none') (List.zipWith xy xCols yCols)
  let Rxyu := NonlinDASys.step_reduce Zxyu order
  -- 3. the largest |dz| per coordinate
  let dzu : Vec 𝕋 m := match du with
    | some I => NonlinDASys.step_absMax I
    | none => none'
  let dz : Vec 𝕋 (n + p + m) := NonlinDASys.step_read (NonlinDASys.step_table
    (NonlinDASys.step_cat (NonlinDASys.step_cat (NonlinDASys.step_absMax dx)
      (NonlinDASys.step_absMax dy)) dzu))
  -- 4. the midpoints and the radius terms of the rows of f, then of g
  let fRows := NonlinDASys.step_rows H.f n dz
  let gRows := NonlinDASys.step_rows H.g p dz
  let Q : Fin (n + p) → Mat 𝕋 (n + p + m) (n + p + m) := Fin.append
    (fun i => NonlinDASys.step_readMat (fRows.getD i.val (#[], zero)).1)
    (fun i => NonlinDASys.step_readMat (gRows.getD i.val (#[], zero)).1)
  -- 5. one map for both, halved, split into the rows of f and of g
  let E := NonlinDASys.step_half (NonlinDASys.step_quadMap Q Rxyu)
  { xMid := NonlinDASys.step_zono (fun i => E.c (Fin.castAdd p i))
      ((NonlinDASys.step_gens E).map fun g i => g (Fin.castAdd p i))
    yMid := NonlinDASys.step_zono (fun i => E.c (Fin.natAdd n i))
      ((NonlinDASys.step_gens E).map fun g i => g (Fin.natAdd n i))
    xRad := NonlinDASys.step_read (NonlinDASys.step_table fun i : Fin n =>
      (fRows.getD i.val (#[], zero)).2)
    yRad := NonlinDASys.step_read (NonlinDASys.step_table fun i : Fin p =>
      (gRows.getD i.val (#[], zero)).2)
    box := box }

/-- A part of the error: the midpoint set plus the box of the radii. -/
@[step_of NonlinDASys.linErrorFloat]
def NonlinDASys.step_error {k : ℕ} (mid : Zonotope (Vec 𝕋 k)) (rad : Vec 𝕋 k) :
    Zonotope (Vec 𝕋 k) :=
  NonlinDASys.step_plus mid (NonlinDASys.step_diagBox rad)

/-- The error of the flow from a remainder: `mid_f - C F⁻¹ mid_g` on common generators, plus the
box of the radii of `f` and that of `g` mapped by `-C F⁻¹`. -/
@[step_of NonlinDASys.linErrorFloat]
def NonlinDASys.step_combine {n p : ℕ} (r : NonlinDASys.RemainderOut 𝕋 n p) (CF : Mat 𝕋 n p) :
    Zonotope (Vec 𝕋 n) :=
  let sub (a : Vec 𝕋 n) (b : Vec 𝕋 p) : Vec 𝕋 n := fun i =>
    subUp (a i) (NonlinDASys.step_mulVec CF b i)
  let mid := NonlinDASys.step_zono (sub r.xMid.c r.yMid.c)
    (List.zipWith sub (NonlinDASys.step_gens r.xMid) (NonlinDASys.step_gens r.yMid))
  NonlinDASys.step_plus (NonlinDASys.step_plus mid (NonlinDASys.step_diagBox r.xRad))
    (NonlinDASys.step_linearMap ((-CF)) (NonlinDASys.step_diagBox r.yRad))

/-- The error of the whole system: the flow's, `f`'s and `g`'s, and the box asked for. -/
@[step_of NonlinDASys.linErrorFloat]
def NonlinDASys.step_whole {n p m : ℕ} (L : NonlinDASys.LinErrorPointIn 𝕋 n p m)
    (R : Zonotope (Vec 𝕋 n)) (Rcor Radd : Zonotope (Vec 𝕋 p)) (U0 : Option (Zonotope (Vec 𝕋 m)))
    (errorOrder zonotopeOrder : ℕ) (H : NonlinDASys.HessianIn 𝕋) :
    Zonotope (Vec 𝕋 n) × Zonotope (Vec 𝕋 n) × Zonotope (Vec 𝕋 p) ×
      List (NonlinDASys.LinErrorBox 𝕋) :=
  let r := NonlinDASys.step_remainder L.xStar L.yStar L.uStar R Rcor Radd U0 errorOrder H
  (NonlinDASys.step_reduce (NonlinDASys.step_combine r L.CFinv) zonotopeOrder,
    NonlinDASys.step_compactZeros (NonlinDASys.step_error r.xMid r.xRad),
    NonlinDASys.step_reduce (NonlinDASys.step_compactZeros (NonlinDASys.step_error r.yMid r.yRad))
      zonotopeOrder,
    [r.box])

/-- The error of a decomposition: each subsystem's remainder at its point and over its sets, its
parts reduced and mapped back by its selections, summed; `g`'s combined by `-C F⁻¹`. -/
@[step_of NonlinDASys.linErrorFloat]
def NonlinDASys.step_composed {n p m : ℕ} (L : NonlinDASys.LinErrorPointIn 𝕋 n p m)
    (R : Zonotope (Vec 𝕋 n)) (Rcor Radd : Zonotope (Vec 𝕋 p)) (U0 : Option (Zonotope (Vec 𝕋 m)))
    (D : NonlinDASys.DecompositionIn 𝕋 n p m) (errorOrder zonotopeOrder : ℕ)
    (hessians : List (NonlinDASys.HessianIn 𝕋)) :
    Option (Zonotope (Vec 𝕋 n) × Zonotope (Vec 𝕋 n) × Zonotope (Vec 𝕋 p) ×
      List (NonlinDASys.LinErrorBox 𝕋)) :=
  let Ry := NonlinDASys.step_plus Rcor Radd
  let start : Option (Zonotope (Vec 𝕋 n) × Zonotope (Vec 𝕋 p) ×
      List (NonlinDASys.LinErrorBox 𝕋) × List (NonlinDASys.HessianIn 𝕋)) :=
    some (NonlinDASys.step_zono (fun _ => zero) [], NonlinDASys.step_zono (fun _ => zero) [], [],
      hessians)
  let sums := D.subsystems.foldl (fun acc s => acc.bind fun st =>
    let (tx, ty, boxes, hs) := st
    match hs with
    | [] => none
    | H :: rest =>
      -- the subsystem's point and its inputs: its neighbours' y and the voltages
      let px := NonlinDASys.step_mulVec s.X L.xStar
      let py := NonlinDASys.step_mulVec s.Y L.yStar
      let pu : Vec 𝕋 s.mi := fun i => addUp (addUp (NonlinDASys.step_mulVec s.Uv D.vGen i)
        (NonlinDASys.step_mulVec s.Uy L.yStar i)) (NonlinDASys.step_mulVec s.Uu L.uStar i)
      let Usub := match U0 with
        | some U => NonlinDASys.step_plus (NonlinDASys.step_linearMap s.Uy Ry)
            (NonlinDASys.step_linearMap s.Uu U)
        | none => NonlinDASys.step_linearMap s.Uy Ry
      let r := NonlinDASys.step_remainder px py pu (NonlinDASys.step_linearMap s.X R)
        (NonlinDASys.step_linearMap s.Y Rcor) (NonlinDASys.step_linearMap s.Y Radd) (some Usub)
        errorOrder H
      -- its parts, reduced, mapped back
      let partX := NonlinDASys.step_reduce
        (NonlinDASys.step_compactZeros (NonlinDASys.step_error r.xMid r.xRad)) zonotopeOrder
      let partY := NonlinDASys.step_reduce
        (NonlinDASys.step_compactZeros (NonlinDASys.step_error r.yMid r.yRad)) zonotopeOrder
      some (NonlinDASys.step_plus tx (NonlinDASys.step_linearMap (fun i j => s.X j i) partX),
        NonlinDASys.step_plus ty (NonlinDASys.step_linearMap (fun i j => s.Y j i) partY),
        boxes ++ [r.box], rest)) start
  sums.map fun st =>
    let (tx, ty, boxes, _) := st
    let ey := NonlinDASys.step_reduce ty zonotopeOrder
    (NonlinDASys.step_reduce (NonlinDASys.step_plus tx
      (NonlinDASys.step_linearMap ((-L.CFinv)) ey)) zonotopeOrder, tx, ey, boxes)


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The linearization error of CORA.cpp's DAE step over `R`, with the assumed error `Vy` of `g`,
the centered inputs `U0` and the decomposition `dec`; the second derivatives are `hessians`. -/
def NonlinDASys.linErrorFloat {n p m : ℕ} (L : NonlinDASys.LinErrorPointIn 𝕋 n p m)
    (R : Zonotope (Vec 𝕋 n)) (Vy : Zonotope (Vec 𝕋 p)) (U0 : Option (Zonotope (Vec 𝕋 m)))
    (dec : Option (NonlinDASys.DecompositionIn 𝕋 n p m)) (errorOrder zonotopeOrder : ℕ)
    (hessians : List (NonlinDASys.HessianIn 𝕋)) : Option (NonlinDASys.LinErrorOut 𝕋 n p) :=
  -- 1. -F⁻¹, and the algebraic variables that depend on R
  let mFinv := (-L.Finv)
  let RD := NonlinDASys.step_plusPoint (NonlinDASys.step_linearMap L.D R) L.gStar
  let Rcor := NonlinDASys.step_linearMap mFinv RD
  -- 2. those that do not: the assumed error of g and the inputs
  let withInputs (Z : Zonotope (Vec 𝕋 p)) := match U0 with
    | some U => NonlinDASys.step_plus Z (NonlinDASys.step_linearMap L.E U)
    | none => Z
  let Radd := NonlinDASys.step_linearMap mFinv (withInputs Vy)
  -- 3. the error of the flow, of f and of g
  let parts := match dec with
    | none => hessians.head?.map
        (NonlinDASys.step_whole L R Rcor Radd U0 errorOrder zonotopeOrder)
    | some D => NonlinDASys.step_composed L R Rcor Radd U0 D errorOrder zonotopeOrder hessians
  parts.map fun st =>
    let (set, x, y, boxes) := st
    -- 4. the algebraic variables over the step, and the bounds
    let alg := NonlinDASys.step_reduce (NonlinDASys.step_plusPoint (NonlinDASys.step_linearMap
      mFinv (NonlinDASys.step_plus (withInputs RD) y)) L.yStar) zonotopeOrder
    { set := set, bound := NonlinDASys.step_bound set,
      boundX := NonlinDASys.step_bound x, boundY := NonlinDASys.step_bound y, algebraic := alg,
      boxes := boxes }

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
