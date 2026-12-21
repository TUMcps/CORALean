module

public import CORALean.Global.LinProg.LinprogFloat
public import CORALean.Global.LinProg.Certify.Operations.Certify
public import CORALean.Global.LinProg.HalfspaceRows
public import CORALean.Global.Float.Sqrt

@[expose] public section

/-!
# The linear programs CORA.cpp runs over a halfspace polytope

CORA.cpp's `priv_linear_programs.cpp` and `linear_programs.cpp` on `linprogFloat`, every operation
in its order: the support function, emptiness, boundedness, the box of the coordinates, the
Chebyshev center, membership in a hull and its extreme points (rows `A x ≤ b`, `Ae x = be`, free
variables), and the programs over such rows cut by a box. A norm is the format's machine root
(`sqrtUp 0`): meaningful at the round-to-nearest scalar. The one-dimensional emptiness and
boundedness (CORA.cpp reads the vertices) are not here. `inHullCertified` and
`extremePointsCertified` keep a membership only where the hull program's weights hold exactly
(`LinProg.certify`), CORA.cpp's checked `priv_in_hull` and `priv_extreme_points`.

## Inputs
* `H` – the rows of the polytope
* the direction, the cost, the box, the points, as each operation names them

## Output
* each operation's result, or the error `linprogFloat` raises
-/

-- Authors:       Claude Sonnet 5.5, Claude Opus 5.5
-- Written:       16-December-2026
-- Last update:   21-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]


namespace HalfspacePrograms


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- Infinity. -/
@[step_of supportFloat]
def step_infFloat : 𝕋 := divUp one zero

/-- A quiet NaN. -/
@[step_of chebyshevCenterFloat]
def step_nanFloat : 𝕋 := divUp zero zero

/-- `x > 0`. -/
@[step_of supportFloat]
def step_positiveFloat (x : 𝕋) : Bool := ltStrict zero x

/-- `|x|`. -/
@[step_of isEmptyFloat]
def step_absFloat (x : 𝕋) : 𝕋 := maximum x (neg x)

/-- `std::isinf(x)`. -/
@[step_of chebyshevCenterFloat]
def step_isInfFloat (x : 𝕋) : Bool := le (step_infFloat (𝕋 := 𝕋)) (step_absFloat x)

/-- The machine epsilon `2^-52` of `double`. -/
@[step_of isEmptyFloat]
def step_epsFloat : 𝕋 := ratUp ((1 : ℚ) / 2 ^ 52)

/-- The rows row-major. -/
@[step_of supportFloat]
def step_flattenFloat (rows : Array (Array 𝕋)) : Array 𝕋 := rows.foldl (· ++ ·) #[]

/-- The program `min f'x` over the rows, free variables. -/
@[step_of supportFloat]
def step_freeProgramFloat (H : HalfspaceRows 𝕋) (f : Array 𝕋) : LinProg 𝕋 :=
  { n := H.n, f, Aineq := step_flattenFloat H.A, bineq := H.b, Aeq := step_flattenFloat H.Ae,
    beq := H.be, lb := #[], ub := #[] }

/-- What a program that has no result is taken for: infeasible. -/
@[step_of supportFloat]
def step_noResultFloat : LinProgResult 𝕋 :=
  { status := .infeasible, x := #[], fval := step_nanFloat, dualIneq := #[], dualEq := #[] }

/-- The result of `min f'x` over the rows. -/
@[step_of supportFloat]
def step_solveFloat (H : HalfspaceRows 𝕋) (f : Array 𝕋) : Except String (LinProgResult 𝕋) := do
  let rs ← linprogFloat (step_freeProgramFloat H f) [f]
  pure (rs.headD step_noResultFloat)

/-- The direction negated for the maximum. -/
@[step_of supportFloat]
def step_objectiveFloat (direction : Array 𝕋) (upper : Bool) : Array 𝕋 :=
  if upper then direction.map neg else direction

/-- The answer of a program that is empty (`∓∞`) or unbounded (`±∞`, the point at infinity
along the improving direction). -/
@[step_of supportFloat]
def step_supportOfFloat (r : LinProgResult 𝕋) (f : Array 𝕋) (upper : Bool) :
    HalfspaceSupport 𝕋 :=
  let inf : 𝕋 := step_infFloat
  match r.status with
  | .optimal => { status := .optimal, value := if upper then neg r.fval else r.fval, x := r.x }
  | .infeasible => { status := .infeasible, value := if upper then neg inf else inf, x := #[] }
  | .unbounded =>
    -- the point at infinity along the improving direction
    let toward := f.map fun fi =>
      if step_positiveFloat fi then neg inf else if ltStrict fi zero then inf else zero
    { status := .unbounded, value := if upper then inf else neg inf, x := toward }

/-- Whether a row `0 ≤ b` or `0 = b` cannot hold: it has only zeros and `b < 0`, resp. `b ≠ 0`. -/
@[step_of isEmptyFloat]
def step_infeasibleZeroRowFloat (H : HalfspaceRows 𝕋) : Bool :=
  let zeroRow := fun (a : Array 𝕋) => a.all fun x => le (step_absFloat x) step_epsFloat
  (List.range H.A.size).any (fun i =>
    zeroRow (H.A.getD i #[]) && ltStrict (H.b.getD i zero) zero) ||
    (List.range H.Ae.size).any (fun i =>
      zeroRow (H.Ae.getD i #[]) && ltStrict step_epsFloat (step_absFloat (H.be.getD i zero)))

/-- Whether some row restricts coordinate `j`. -/
@[step_of isBoundedFloat]
def step_restrictedFloat (H : HalfspaceRows 𝕋) (j : ℕ) : Bool :=
  let nonzero := fun (a : Array 𝕋) => !(le (a.getD j zero) zero && le zero (a.getD j zero))
  H.A.any nonzero || H.Ae.any nonzero

/-- The direction of axis `i` in `n` dimensions, the all-ones negative for `i = n`. -/
@[step_of isBoundedFloat]
def step_axisOrDiagonalFloat (n i : ℕ) : Array 𝕋 :=
  if i < n then (Array.replicate n zero).set! i one else Array.replicate n (neg one)

/-- The program of the Chebyshev center: variables `(x, r)`, maximize `r` with `a_i x + |a_i| r ≤
b_i`, `Ae x = be`, `r ≥ 0`. -/
@[step_of chebyshevCenterFloat]
def step_chebyshevProgramFloat (H : HalfspaceRows 𝕋) : LinProg 𝕋 :=
  let inf : 𝕋 := step_infFloat
  -- every row gets the length of the row as the coefficient of the radius
  let rows := H.A.map fun row =>
    row.push (sqrtUp 0 (row.foldl (fun s a => addUp s (mulUp a a)) zero))
  -- the equalities do not involve the radius
  let eqRows := H.Ae.map fun row => row.push zero
  { n := H.n + 1, f := (Array.replicate H.n zero).push (neg one),
    Aineq := step_flattenFloat rows, bineq := H.b, Aeq := step_flattenFloat eqRows, beq := H.be,
    lb := (Array.replicate H.n (neg inf)).push zero, ub := #[] }

/-- The feasibility program of the hull: `∑ λ_k v_k = x`, `∑ λ_k = 1`, `λ ≥ 0`. -/
@[step_of inHullFloat]
def step_hullProgramFloat (points : Array (Array 𝕋)) (x : Array 𝕋) : LinProg 𝕋 :=
  let p := points.size
  { n := p, f := Array.replicate p zero,
    Aeq := (List.range x.size).foldl (fun a i => a ++ points.map fun v => v.getD i zero) #[] ++
      Array.replicate p one,
    beq := x.push one, Aineq := #[], bineq := #[], lb := Array.replicate p zero, ub := #[] }

/-- The points still kept, except the point `i`. -/
@[step_of extremePointsFloat]
def step_othersFloat (points : Array (Array 𝕋)) (keep : Array Bool) (i : ℕ) : Array (Array 𝕋) :=
  (List.range points.size).foldl (fun os k =>
    if k != i && keep.getD k false then os.push (points.getD k #[]) else os) #[]


/-- The program over the rows of a single polytope and the box `[lb, ub]`. -/
@[step_of boxProgramsFloat]
def step_boxProgramFloat (H : HalfspaceRows 𝕋) (lb ub : Array 𝕋) : LinProg 𝕋 :=
  { n := H.n, f := #[], Aineq := step_flattenFloat H.A, bineq := H.b,
    Aeq := step_flattenFloat H.Ae, beq := H.be, lb, ub }

/-- The program without variables: its rows read `0 ≤ b` and `0 = be`, which hold up to the
feasibility tolerance of the simplex method; the optimum is `0`. -/
@[step_of boxProgramsFloat]
def step_noVariablesFloat (lp : LinProg 𝕋) : LinProgResult 𝕋 :=
  let tol : 𝕋 := ratUp ((1 : ℚ) / 10 ^ 8)
  let small := fun (x : 𝕋) => le (step_absFloat x) tol
  let feasible := lp.beq.all small && lp.bineq.all (fun x => le (neg tol) x)
  { status := if feasible then .optimal else .infeasible, x := #[],
    fval := if feasible then zero else step_nanFloat, dualIneq := #[], dualEq := #[] }

/-- The program with each of the costs, which share phase 1. -/
@[step_of boxProgramsFloat]
def step_solveCostsFloat (lp : LinProg 𝕋) (costs : List (Array 𝕋)) :
    Except String (List (LinProgResult 𝕋)) :=
  if lp.n > 0 then linprogFloat lp costs else pure (costs.map fun _ => step_noVariablesFloat lp)

/-- The unit costs of both ends of every coordinate: `e_j`, then `-e_j`. -/
@[step_of boxProgramsFloat]
def step_unitCostsFloat (n : ℕ) : List (Array 𝕋) :=
  (List.range n).flatMap fun j =>
    [(Array.replicate n zero).set! j one, (Array.replicate n zero).set! j (neg one)]

/-- The halfspaces of the program: its rows, then the finite lower and upper sides of the box, and
its equalities. -/
@[step_of boxProgramsFloat]
def step_boxHalfspacesFloat (lp : LinProg 𝕋) (H : HalfspaceRows 𝕋) : HalfspaceRows 𝕋 :=
  -- the finite sides of the box as rows
  let sides := [(neg one, lp.lb), (one, lp.ub)].foldl (fun (rows, bs) (sign, side) =>
    (List.range lp.n).foldl (fun (rows, bs) j =>
      let x := side.getD j zero
      if step_isInfFloat x then (rows, bs)
      else (rows.push ((Array.replicate lp.n zero).set! j sign), bs.push (mulUp sign x)))
      (rows, bs)) (H.A, H.b)
  { H with A := sides.1, b := sides.2 }


-- =====================================  MAIN DEFINITION  ====================================== --

end HalfspacePrograms

open HalfspacePrograms

/-- `priv_support`: the maximum (`upper`) or minimum of `direction'x` over the rows; without any
row unbounded. -/
def supportFloat (H : HalfspaceRows 𝕋) (direction : Array 𝕋) (upper : Bool) :
    Except String (HalfspaceSupport 𝕋) := do
  -- 1. without any constraint the set is R^n
  if H.A.isEmpty && H.Ae.isEmpty then
    let inf : 𝕋 := step_infFloat
    return { status := .unbounded, value := if upper then inf else neg inf, x := #[] }
  -- 2. the objective: the direction, negated for the maximum
  let f := step_objectiveFloat direction upper
  -- 3. the program min f'x over the polytope
  let r ← step_solveFloat H f
  -- 4. its optimum, or the infinity of an empty or an unbounded set
  pure (step_supportOfFloat r f upper)

/-- `priv_is_empty`, for `n ≠ 1`: whether the polytope has no point, by a primal program. -/
def isEmptyFloat (H : HalfspaceRows 𝕋) : Except String Bool := do
  -- 1. in 1D CORA.cpp reads the vertices of the compacted set: not here
  if H.n = 1 then throw "isEmpty: the one-dimensional case reads the vertices, not served"
  -- 2. without rows the set is R^n
  if H.b.isEmpty && H.be.isEmpty then return false
  -- 3. a row 0 ≤ b with b < 0 or 0 = b with b ≠ 0 has no solution
  if step_infeasibleZeroRowFloat H then return true
  -- 4. without coordinates the rows are trivial
  if H.n = 0 then return false
  -- 5. else a program with the zero objective is infeasible
  let r ← step_solveFloat H (Array.replicate H.n zero)
  pure (r.status == .infeasible)

/-- `priv_is_bounded`, for `n ≠ 1`: no coordinate is free and the support function along the axes
and the diagonal of a simplex is finite. -/
def isBoundedFloat (H : HalfspaceRows 𝕋) : Except String Bool := do
  -- 1. in 1D CORA.cpp reads the vertices: not here
  if H.n = 1 then throw "isBounded: the one-dimensional case reads the vertices, not served"
  -- 2. a coordinate that no row restricts is free
  if !((List.range H.n).all (step_restrictedFloat H)) then return false
  -- 3. the support function along the axes and the diagonal (an empty set is bounded)
  for i in List.range (H.n + 1) do
    let s ← supportFloat H (step_axisOrDiagonalFloat H.n i) true
    if s.status == .unbounded then return false
    if s.status == .infeasible then return true
  pure true

/-- `priv_chebyshev_center`: the center of the largest ball, none if empty, NaNs if the radius is
unbounded. -/
def chebyshevCenterFloat (H : HalfspaceRows 𝕋) : Except String (Option (Array 𝕋)) := do
  -- 1. the program in the variables (x, r) that maximizes the radius r
  let lp := step_chebyshevProgramFloat H
  -- 2. its solution
  let rs ← linprogFloat lp [lp.f]
  let r := rs.headD step_noResultFloat
  match r.status with
  -- 3. no solution: empty
  | .infeasible => pure none
  -- 4. a radius without bound: the center is not defined
  | .unbounded => pure (some (Array.replicate H.n step_nanFloat))
  -- 5. the center x
  | .optimal => pure (some (r.x.extract 0 H.n))

/-- `priv_box_bounds`: the least and the largest value of every coordinate, none if empty. -/
def boxBoundsFloat (H : HalfspaceRows 𝕋) : Except String (Option (Array 𝕋 × Array 𝕋)) := do
  let mut lower : Array 𝕋 := #[]
  let mut upper : Array 𝕋 := #[]
  -- each coordinate's largest value first, which reveals an empty set, then its least
  for i in List.range H.n do
    let direction := (Array.replicate H.n zero).set! i one
    let up ← supportFloat H direction true
    if up.status == .infeasible then return none
    upper := upper.push up.value
    lower := lower.push (← supportFloat H direction false).value
  pure (some (lower, upper))

/-- `priv_in_hull`: whether `x` is in the hull of the points, by a feasibility program. -/
def inHullFloat (points : Array (Array 𝕋)) (x : Array 𝕋) : Except String Bool := do
  -- 1. no point has no hull
  if points.isEmpty then return false
  -- 2. the program: weights λ ≥ 0 that sum to 1 and combine the points to x
  let lp := step_hullProgramFloat points x
  -- 3. the point is in the hull if the program has a solution
  let rs ← linprogFloat lp [lp.f]
  pure ((rs.headD step_noResultFloat).status == .optimal)

/-- `priv_extreme_points`: the indices of the extreme points of the cloud, in order; of equal
points the first is kept. -/
def extremePointsFloat (points : Array (Array 𝕋)) : Except String (Array ℕ) := do
  -- 1. which points are kept
  let mut keep := Array.replicate points.size true
  -- 2. from the back, so that of equal points the first stays: a point in the others' hull goes
  for i' in List.range points.size do
    let i := points.size - 1 - i'
    let others := step_othersFloat points keep i
    if !others.isEmpty && (← inHullFloat others (points.getD i #[])) then
      keep := keep.set! i false
  -- 3. the indices of the points that are kept
  pure ((List.range points.size).filter (fun i => keep.getD i false)).toArray

/-- `priv_in_hull`, checked: whether `x` is proved in the hull of the points, by weights of the
feasibility program that hold exactly (`LinProg.certify`). -/
def inHullCertified [SoundFloatArithmetic 𝕋] [ToRat 𝕋] (points : Array (Array 𝕋)) (x : Array 𝕋) :
    Except String Bool := do
  -- 1. no point has no hull
  if points.isEmpty then return false
  -- 2. the program: weights λ ≥ 0 that sum to 1 and combine the points to x
  let lp := step_hullProgramFloat points x
  -- 3. the point is in the hull if the solver's weights hold exactly
  let qs ← lp.certify [lp.f]
  pure (qs.any fun q => q.2.point.isSome)

/-- `priv_extreme_points`, checked: the indices of the points not proved in the hull of the others
kept, in order; of equal points the first is kept. -/
def extremePointsCertified [SoundFloatArithmetic 𝕋] [ToRat 𝕋] (points : Array (Array 𝕋)) :
    Except String (Array ℕ) := do
  -- 1. which points are kept
  let mut keep := Array.replicate points.size true
  -- 2. from the back (of equal points the first stays): a point proved in the others' hull goes
  for i' in List.range points.size do
    let i := points.size - 1 - i'
    let others := step_othersFloat points keep i
    if !others.isEmpty && (← inHullCertified others (points.getD i #[])) then
      keep := keep.set! i false
  -- 3. the indices of the points that are kept
  pure ((List.range points.size).filter (fun i => keep.getD i false)).toArray


/-- The programs over a polytope cut by a box, prepared for many costs: the program (`LinProg`
without a cost). -/
structure BoxPrograms (𝕋 : Type) where
  /-- The rows of the polytope. -/
  rows : HalfspaceRows 𝕋
  /-- The program over the rows and the box. -/
  lp : LinProg 𝕋

/-- `Polytope::linear_programs`: the rows of the polytope and the box `[lb, ub]` as the bounds of
every program. -/
def boxProgramsFloat (H : HalfspaceRows 𝕋) (lb ub : Array 𝕋) : BoxPrograms 𝕋 :=
  { rows := H, lp := step_boxProgramFloat H lb ub }

/-- `LinearPrograms::is_empty`: whether no point of the polytope lies in the box. -/
def BoxPrograms.isEmptyFloat (P : BoxPrograms 𝕋) : Except String Bool := do
  -- 1. the box alone has a point
  if P.lp.bineq.isEmpty && P.lp.beq.isEmpty then return false
  -- 2. a program for the point
  let rs ← step_solveCostsFloat P.lp [Array.replicate P.lp.n zero]
  pure (!((rs.headD (step_noVariablesFloat P.lp)).status == .optimal))

/-- `LinearPrograms::range`: the least and the largest value of `f'x`, none if there is no point
or the range is unbounded. -/
def BoxPrograms.rangeFloat (P : BoxPrograms 𝕋) (f : Array 𝕋) : Except String (Option (𝕋 × 𝕋)) := do
  -- 1. both ends from the programs of f and -f
  let rs ← step_solveCostsFloat P.lp [f, f.map neg]
  match rs with
  | [lower, upper] =>
    -- 2. no end, else the range
    if lower.status != .optimal || upper.status != .optimal then pure none
    else pure (some (lower.fval, neg upper.fval))
  | _ => throw "range: two programs were solved"

/-- `LinearPrograms::maximum`: the largest value of `f'x` and a point that takes it, none if
empty or unbounded. -/
def BoxPrograms.maximumFloat (P : BoxPrograms 𝕋) (f : Array 𝕋) :
    Except String (Option (BoxMaximum 𝕋)) := do
  -- 1. the maximum of f is the negated minimum of -f
  let rs ← step_solveCostsFloat P.lp [f.map neg]
  match rs with
  | [best] => pure (if best.status == .optimal then some ⟨neg best.fval, best.x⟩ else none)
  | _ => throw "maximum: one program was solved"

/-- `LinearPrograms::bounds`: the least and the largest value of every coordinate. -/
def BoxPrograms.boundsFloat (P : BoxPrograms 𝕋) : Except String (Array 𝕋 × Array 𝕋) := do
  -- 1. the unit costs of both ends of every coordinate, solved together
  let solved ← step_solveCostsFloat P.lp (step_unitCostsFloat P.lp.n)
  let fvals := (solved.map (·.fval)).toArray
  -- 2. the bounds of every coordinate
  pure ((List.range P.lp.n).toArray.map (fun j => fvals.getD (2 * j) zero),
    (List.range P.lp.n).toArray.map (fun j => neg (fvals.getD (2 * j + 1) zero)))

/-- `LinearPrograms::chebyshev_center`: the center of the largest ball in the polytope and
the box. -/
def BoxPrograms.chebyshevCenterFloat (P : BoxPrograms 𝕋) : Except String (Option (Array 𝕋)) :=
  -- 1. the halfspaces of the program, 2. the center of the largest ball
  _root_.CORALean.chebyshevCenterFloat (step_boxHalfspacesFloat P.lp P.rows)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
