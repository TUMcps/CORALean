module

public import CORALean.ContDynamics.LinearSys.Operations.LinErrorBoundFloat
public import CORALean.ContDynamics.LinearSys.Operations.LinErrorBoundInitFloat
public import CORALean.ContDynamics.LinearSys.Definitions.ReachAdaptive
public import CORALean.Global.Float.RatUp
public import CORALean.Global.Float.Sqrt

@[expose] public section

/-!
# CORA.cpp's adaptive reachability of linear systems with a bound on the error

CORA.cpp's `priv_reach_adaptive` (CORA's `priv_reach_adaptive.m`, the tuning of [1, Alg. 2]),
every operation in its order, so that a run at the round-to-nearest scalar is CORA.cpp's on its
lean backend bit for bit. Per step, trial step sizes until the accumulating error of the input's
particular solution and the non-accumulating errors (linear combination, curvature of state and
input, time dependency) meet the bounds `LinErrorBound` gives; the input's solution is propagated
and reduced by the girard metric within its budget; the output sets are mapped by `C`. With
`verify`, steps where every specification is verified propagate only the time-point set.

## Inputs
* `p` – Newton steps of a square root (unused at `nearest`)
* `P` – the problem: the system, the sets, the horizon, the exponentials and the weights
* `specTimes` – the unverified times per specification
* `error` – the bound on the error
* `verify` – whether the run verifies (propagates only where unverified)
* `taylor` – the cache the runs of a verification share
* `save` – the save data the runs of a verification share

## Output
* the output sets, the cache and the save data after the run; the error CORA.cpp raises

## References

* [1] [M. Wetzlinger, N. Kochdumper, S. Bak and M. Althoff. "Fully-Automated Verification of Linear
      Systems Using Inner- and Outer-Approximations of Reachable Sets". IEEE Transactions on
      Automatic Control,
      2023.](../../../../../references/2023/wetzlinger-fully-automated-verification.md)
-/

-- Authors:       Claude Opus 5.5
-- Written:       16-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps LinearSys.Dense

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]

-- the cache through its calls and a run's state through its steps, failing as CORA.cpp raises
local notation "TaylorM" => StateT (LinearSys.TaylorCache 𝕋) (Except String)
local notation "RunM" => StateT (LinearSys.AdaptiveRun 𝕋) (Except String)


-- ------------------------------------------  STEPS  ------------------------------------------- --

namespace LinearSys.Dense


/-- Entry `(i, j)`, zero outside. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_atFloat (M : LinearSys.Dense 𝕋) (i j : ℕ) : 𝕋 := M.d.getD (i * M.c + j) zero

/-- The matrix `(r, c)` of the entries `f i j`. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_ofFnFloat (r c : ℕ) (f : ℕ → ℕ → 𝕋) : LinearSys.Dense 𝕋 :=
  ⟨r, c, (Array.range (r * c)).map fun k => f (k / c) (k % c)⟩

/-- The sum `x₀ + (x₁ + (… + (xₙ₋₁ + 0)))` of `f 0, …, f (n - 1)`. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_sumRightFloat (n : ℕ) (f : ℕ → 𝕋) : 𝕋 :=
  (List.range n).foldr (fun q acc => addUp (f q) acc) zero

/-- The zero matrix `(r, c)`. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_zerosFloat (r c : ℕ) : LinearSys.Dense 𝕋 := ⟨r, c, Array.replicate (r * c) zero⟩

/-- The identity `(n, n)`. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_eyeFloat (n : ℕ) : LinearSys.Dense 𝕋 :=
  step_ofFnFloat n n fun i j => if i = j then one else zero

/-- The column `(n, 1)` of a vector. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_colFloat (v : Array 𝕋) : LinearSys.Dense 𝕋 := ⟨v.size, 1, v⟩

/-- The transpose. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_transposeFloat (M : LinearSys.Dense 𝕋) : LinearSys.Dense 𝕋 :=
  step_ofFnFloat M.c M.r fun i j => step_atFloat M j i

/-- `f` entry by entry. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_mapFloat (M : LinearSys.Dense 𝕋) (f : 𝕋 → 𝕋) : LinearSys.Dense 𝕋 :=
  ⟨M.r, M.c, M.d.map f⟩

/-- `f` on the entries of two matrices of one shape. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_zipFloat (A B : LinearSys.Dense 𝕋) (f : 𝕋 → 𝕋 → 𝕋) : LinearSys.Dense 𝕋 :=
  step_ofFnFloat A.r A.c fun i j => f (step_atFloat A i j) (step_atFloat B i j)

/-- `A + B`. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_addFloat (A B : LinearSys.Dense 𝕋) : LinearSys.Dense 𝕋 := step_zipFloat A B addUp

/-- `A - B`. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_subFloat (A B : LinearSys.Dense 𝕋) : LinearSys.Dense 𝕋 := step_zipFloat A B subUp

/-- `A s`. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_scaleFloat (A : LinearSys.Dense 𝕋) (s : 𝕋) : LinearSys.Dense 𝕋 :=
  step_mapFloat A fun x => mulUp x s

/-- `|A|`. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_absFloat (A : LinearSys.Dense 𝕋) : LinearSys.Dense 𝕋 := step_mapFloat A absolute

/-- torch's `maximum(a, b)`: `a` if NaN, else `a > b ? a : b`. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_maxFloat (a b : 𝕋) : 𝕋 := if ToRat.isNaN a then a else if ltStrict b a then a else b

/-- torch's `minimum(a, b)`: `a` if NaN, else `a < b ? a : b`. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_minFloat (a b : 𝕋) : 𝕋 := if ToRat.isNaN a then a else if ltStrict a b then a else b

/-- The sums of `|A|` along each row, as a column `(r, 1)` (`abs_sum`). -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_absSumFloat (A : LinearSys.Dense 𝕋) : LinearSys.Dense 𝕋 :=
  step_ofFnFloat A.r 1 fun i _ => step_sumRightFloat A.c fun j => absolute (step_atFloat A i j)

/-- The sums of `A` down each column, as a column `(c, 1)` (`sum(-2)`, made a column). -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_colSumsFloat (A : LinearSys.Dense 𝕋) : LinearSys.Dense 𝕋 :=
  step_ofFnFloat A.c 1 fun j _ => step_sumRightFloat A.r fun i => step_atFloat A i j

/-- The rows of `A` above those of `B` (`concat(-2)`). -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_vcatFloat (A B : LinearSys.Dense 𝕋) : LinearSys.Dense 𝕋 := ⟨A.r + B.r, A.c, A.d ++ B.d⟩

/-- The columns of `A` left of those of `B` (`concat(-1)`). -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_hcatFloat (A B : LinearSys.Dense 𝕋) : LinearSys.Dense 𝕋 :=
  step_ofFnFloat A.r (A.c + B.c) fun i j =>
    if j < A.c then step_atFloat A i j else step_atFloat B i (j - A.c)

/-- The diagonal matrix of the entries of `v`. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_diagFloat (v : Array 𝕋) : LinearSys.Dense 𝕋 :=
  step_ofFnFloat v.size v.size fun i j => if i = j then v.getD i zero else zero

/-- The 2-norm `√(x₀² + x₁² + …)` of a vector, summed from the left as a loop does. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_vecnormFloat (p : ℕ) (v : Array 𝕋) : 𝕋 :=
  sqrtUp p (v.foldl (fun s x => addUp s (mulUp x x)) zero)

/-- The product `A B`: entry `(i, j)` is `a_{i0} b_{0j} + (a_{i1} b_{1j} + (… + 0))`. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_matmulFloat (A B : LinearSys.Dense 𝕋) : LinearSys.Dense 𝕋 :=
  LinearSys.Dense.step_ofFnFloat A.r B.c fun i j =>
    LinearSys.Dense.step_sumRightFloat A.c fun q =>
      mulUp (LinearSys.Dense.step_atFloat A i q) (LinearSys.Dense.step_atFloat B q j)

end LinearSys.Dense


namespace LinearSys.InverseGaussJordan


/-- `a == b`, the machine's equality where `le` is its order. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_eqFloat (a b : 𝕋) : Bool := le a b && le b a

/-- The tolerance `n eps max|A|` of a pivot, the largest magnitude found by `std::max` from 0. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_toleranceFloat (M : Array 𝕋) (n : ℕ) : 𝕋 :=
  let maxAbs := M.foldl (fun m v => if ltStrict m (absolute v) then absolute v else m) zero
  mulUp (mulUp (ratUp (n : ℚ)) (ratUp ((1 : ℚ) / 2 ^ 52))) maxAbs

/-- The row of the first entry of largest magnitude of column `j` on and below the diagonal. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_pivotRowFloat (M : Array 𝕋) (n j : ℕ) : ℕ :=
  ((List.range n).filter (· > j)).foldl (fun piv i =>
    if ltStrict (absolute (M.getD (piv * n + j) zero)) (absolute (M.getD (i * n + j) zero))
    then i else piv) j

/-- Rows `j` and `piv` exchanged. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_swapFloat (M : Array 𝕋) (n j piv : ℕ) : Array 𝕋 :=
  if piv = j then M else
  (List.range n).foldl (fun M c =>
    let a := M.getD (j * n + c) zero
    let b := M.getD (piv * n + c) zero
    (M.setIfInBounds (j * n + c) b).setIfInBounds (piv * n + c) a) M

/-- Row `j` divided by `d`. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_scaleRowFloat (M : Array 𝕋) (n j : ℕ) (d : 𝕋) : Array 𝕋 :=
  (List.range n).foldl (fun M c => M.modify (j * n + c) fun x => divUp x d) M

/-- The multiple `f` of row `j` subtracted from row `i`, from column `from` on. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_subRowFloat (M : Array 𝕋) (n i j start : ℕ) (f : 𝕋) : Array 𝕋 :=
  ((List.range n).filter (· ≥ start)).foldl (fun M c =>
    M.modify (i * n + c) fun x => subUp x (mulUp f (M.getD (j * n + c) zero))) M

/-- One column `j`: pivot, exchange, scale, clear; `none` if the pivot is too small. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_columnFloat (n : ℕ) (tol : 𝕋) (st : Array 𝕋 × Array 𝕋) (j : ℕ) :
    Option (Array 𝕋 × Array 𝕋) :=
  let (M, inv) := st
  let piv := step_pivotRowFloat M n j
  if le (absolute (M.getD (piv * n + j) zero)) tol then none else
  let M := step_swapFloat M n j piv
  let inv := step_swapFloat inv n j piv
  let d := M.getD (j * n + j) zero
  let M := step_scaleRowFloat M n j d
  let inv := step_scaleRowFloat inv n j d
  some <| (List.range n).foldl (fun (M, inv) i =>
    let f := M.getD (i * n + j) zero
    if i = j || step_eqFloat f zero then (M, inv)
    else (step_subRowFloat M n i j j f, step_subRowFloat inv n i j 0 f)) (M, inv)

/-- CORA.cpp's `priv_inverse`: Gauss-Jordan elimination with partial pivoting from the identity;
`none` if `A` is singular to the tolerance `n eps max|A|`. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_inverseFloat (A : LinearSys.Dense 𝕋) : Option (LinearSys.Dense 𝕋) := do
  -- 1. the number of rows, and the identity that becomes the inverse
  let n := A.r
  let I : Array 𝕋 := (Array.range (n * n)).map fun k => if k / n = k % n then one else zero
  -- 2. a pivot below size * eps * max|A| counts as zero
  let tol := step_toleranceFloat A.d n
  -- 3. the columns in order; none if one has no pivot
  let (_, inv) ← (List.range n).foldlM (step_columnFloat n tol)
    (A.d, I)
  -- 4. the inverse
  pure ⟨n, n, inv⟩

end LinearSys.InverseGaussJordan


namespace LinearSys.Norm2Jacobi


/-- The double `m 2^-e`, exactly. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_litFloat (m e : ℕ) : 𝕋 := ratUp ((m : ℚ) / 2 ^ e)

/-- `a == b`, the machine's equality where `le` is its order. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_eqFloat (a b : 𝕋) : Bool := le a b && le b a

/-- The squared off-diagonal and diagonal parts, summed row by row from the left. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_partsFloat (a : Array 𝕋) (d : ℕ) : 𝕋 × 𝕋 :=
  (List.range (d * d)).foldl (fun (off, diag) k =>
    let x := a.getD k zero
    if k / d = k % d then (off, addUp diag (mulUp x x)) else (addUp off (mulUp x x), diag))
    (zero, zero)

/-- The rotation that zeroes entry `(p, q)`, applied to the columns and then the rows. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_rotateFloat (p : ℕ) (a : Array 𝕋) (d i j : ℕ) : Array 𝕋 :=
  let at_ := fun (a : Array 𝕋) (r c : ℕ) => a.getD (r * d + c) zero
  let apq := at_ a i j
  if step_eqFloat apq zero then a else
  -- the angle
  let theta := divUp (subUp (at_ a j j) (at_ a i i)) (mulUp (addUp one one) apq)
  let sgn : 𝕋 := if le zero theta then one else neg one
  let t := divUp sgn (addUp (absolute theta) (sqrtUp p (addUp (mulUp theta theta) one)))
  let c := divUp one (sqrtUp p (addUp (mulUp t t) one))
  let sn := mulUp t c
  -- the columns i and j, then the rows i and j
  let a := (List.range d).foldl (fun a k =>
    let akp := at_ a k i
    let akq := at_ a k j
    (a.setIfInBounds (k * d + i) (subUp (mulUp c akp) (mulUp sn akq))).setIfInBounds (k * d + j)
      (addUp (mulUp sn akp) (mulUp c akq))) a
  (List.range d).foldl (fun a k =>
    let apk := at_ a i k
    let aqk := at_ a j k
    (a.setIfInBounds (i * d + k) (subUp (mulUp c apk) (mulUp sn aqk))).setIfInBounds (j * d + k)
      (addUp (mulUp sn apk) (mulUp c aqk))) a

/-- One sweep: every pair `p < q` once, in order. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_sweepFloat (p : ℕ) (a : Array 𝕋) (d : ℕ) : Array 𝕋 :=
  (List.range d).foldl (fun a i =>
    ((List.range d).filter (· > i)).foldl (fun a j => step_rotateFloat p a d i j) a) a

/-- The sweeps until the off-diagonal part vanishes, at most `fuel`. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_jacobiFloat (p : ℕ) (a : Array 𝕋) (d : ℕ) : ℕ → Array 𝕋
  | 0 => a
  | fuel + 1 =>
    let (off, diag) := step_partsFloat a d
    if le off (mulUp (step_litFloat 178405961588245 147)
        (addUp diag (step_litFloat 6032057205060441 1049))) then a
    else step_jacobiFloat p (step_sweepFloat p a d) d fuel

/-- The power method's steps from `x` with the eigenvalue `lambda`, at most `fuel`; the root of
the eigenvalue, 0 if an iterate vanishes. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_powerFloat (p : ℕ) (a : Array 𝕋) (d : ℕ) (x : Array 𝕋) (lambda : 𝕋) : ℕ → 𝕋
  | 0 => sqrtUp p lambda
  | fuel + 1 =>
    let y := (Array.range d).map fun i =>
      (List.range d).foldl (fun s j => addUp s (mulUp (a.getD (i * d + j) zero) (x.getD j zero)))
        zero
    let ny := LinearSys.Dense.step_vecnormFloat p y
    if step_eqFloat ny zero then zero else
    let x := y.map fun v => divUp v ny
    if le (absolute (subUp ny lambda)) (mulUp (step_litFloat 2535301200456459 101) ny) then
      sqrtUp p ny
    else step_powerFloat p a d x ny fuel

/-- CORA.cpp's `aux_norm2`: the root of the largest eigenvalue of the smaller Gram matrix. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_norm2Float (p : ℕ) (M : LinearSys.Dense 𝕋) : 𝕋 :=
  -- 1. an empty matrix has norm 0
  if M.r = 0 || M.c = 0 then zero else
  -- 2. the smaller Gram matrix
  let Mt := LinearSys.Dense.step_transposeFloat M
  let Gram := if M.r ≤ M.c then M.step_matmulFloat Mt else Mt.step_matmulFloat M
  let d := min M.r M.c
  -- 3. up to 64: Jacobi sweeps, then the largest diagonal entry from 0
  if d ≤ 64 then
    let a := LinearSys.Norm2Jacobi.step_jacobiFloat p Gram.d d 100
    let lmax := (List.range d).foldl (fun m i =>
      let v := a.getD (i * d + i) zero
      if ltStrict m v then v else m) zero
    sqrtUp p lmax
  -- 4. above: the power method from the normalized ones
  else
    let x0 := Array.replicate d (divUp one (sqrtUp p (ratUp (d : ℚ))))
    LinearSys.Norm2Jacobi.step_powerFloat p Gram.d d x0 zero 10000

end LinearSys.Norm2Jacobi


namespace LinearSys.VerifyTimeSwitch


/-- The machine epsilon `2^-52`. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_epsFloat : 𝕋 := ratUp ((1 : ℚ) / 2 ^ 52)

/-- `std::isinf`. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_isInfFloat (a : 𝕋) : Bool :=
  let inf : 𝕋 := divUp one zero
  le inf a || le a (neg inf)

/-- CORA.cpp's `within_tol(a, b, tol)`: equal, or not infinite and `|a - b|` at most `tol` or
`tol min(|a|, |b|)`. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_withinTolFloat (a b tol : 𝕋) : Bool :=
  if le a b && le b a then true else
  if step_isInfFloat a || step_isInfFloat b then false else
  let d := absolute (subUp a b)
  let m := if ltStrict (absolute b) (absolute a) then absolute b else absolute a
  le d tol || le d (mulUp tol m)

/-- `unify`: the intervals of all specifications sorted, overlapping or touching ones merged. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_unifyFloat (times : List (List (𝕋 × 𝕋))) : Array (𝕋 × 𝕋) :=
  let all := times.flatten.mergeSort fun x y =>
    ltStrict x.1 y.1 || (le x.1 y.1 && le y.1 x.1 && le x.2 y.2)
  all.foldl (fun out iv =>
    match out.back? with
    | some last =>
      if le iv.1 last.2 then
        out.set! (out.size - 1) (last.1, if ltStrict last.2 iv.2 then iv.2 else last.2)
      else out.push iv
    | none => out.push iv) #[]

/-- `compact`: an interval whose start is within `eps (final - start)` of the previous end
extends it. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_compactFloat (bounds : Array (𝕋 × 𝕋)) : Array (𝕋 × 𝕋) :=
  if bounds.size ≤ 1 then bounds else
  let tol := mulUp step_epsFloat (subUp (bounds.back?.map (·.2) |>.getD zero)
    (bounds[0]?.map (·.1) |>.getD zero))
  (bounds.extract 1 bounds.size).foldl (fun out iv =>
    match out.back? with
    | some last =>
      if step_withinTolFloat last.2 iv.1 tol then out.set! (out.size - 1) (last.1, iv.2)
      else out.push iv
    | none => out.push iv) #[bounds[0]?.getD (zero, zero)]

/-- CORA.cpp's `time_until_switch`: the first bound of the compact intervals after `t` and not
within `100 eps` of it, as the time until it, and whether it ends an interval. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_switchFloat (bounds : Array (𝕋 × 𝕋)) (t : 𝕋) : Option (𝕋 × Bool) :=
  -- 1. the compact intervals, flattened to lower_1, upper_1, lower_2, ...
  let c := LinearSys.VerifyTimeSwitch.step_compactFloat bounds
  let flat := c.toList.flatMap fun iv => [iv.1, iv.2]
  let tol : 𝕋 := mulUp (ratUp (100 : ℚ)) LinearSys.VerifyTimeSwitch.step_epsFloat
  -- 2. the first one after t is the switch; an upper bound means t is inside
  (flat.zipIdx.find? fun (v, _) =>
    ltStrict t v && !LinearSys.VerifyTimeSwitch.step_withinTolFloat t v tol).map
    fun (v, i) => (subUp v t, (i + 1) % 2 = 0)

end LinearSys.VerifyTimeSwitch


namespace LinearSys.TaylorLinSys

/-- The cache of `A`: its first power is `A`. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_initFloat (A : LinearSys.Dense 𝕋) : LinearSys.TaylorCache 𝕋 := ⟨A, #[A], none, #[]⟩

/-- `1e-10`, the step sizes that share an entry. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_matchTolFloat : 𝕋 := ratUp ((7737125245533627 : ℚ) / 2 ^ 86)

/-- The index of the entry of `dt`: the first within `1e-10` of it. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_findFloat (T : LinearSys.TaylorCache 𝕋) (dt : 𝕋) : Option ℕ :=
  T.steps.findIdx? fun s =>
    LinearSys.VerifyTimeSwitch.step_withinTolFloat s.dt dt step_matchTolFloat

/-- The index of the entry of `dt`, made empty if it is new. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_entryFloat (dt : 𝕋) : TaylorM ℕ := do
  let T ← get
  match step_findFloat T dt with
  | some i => pure i
  | none =>
    set { T with steps := T.steps.push ⟨dt, #[], none, none, none⟩ }
    pure T.steps.size

/-- `A^i` for `i ≥ 1`, each power the one before times `A`. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_powerFloat (i : ℕ) : TaylorM (LinearSys.Dense 𝕋) := do
  let T ← get
  let rec grow (P : Array (LinearSys.Dense 𝕋)) : ℕ → Array (LinearSys.Dense 𝕋)
    | 0 => P
    | k + 1 => if P.size < i then grow (P.push ((P.back?.getD T.A).step_matmulFloat T.A)) k else P
  let P := grow T.powers i
  set { T with powers := P }
  pure (P.getD (i - 1) T.A)

/-- `dt^i / i!`, built up term by term in the entry of `dt`. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_dtoverfacFloat (dt : 𝕋) (i : ℕ) : TaylorM 𝕋 := do
  let e ← step_entryFloat dt
  let T ← get
  let s := T.steps.getD e ⟨dt, #[], none, none, none⟩
  let v0 := if s.dtoverfac.isEmpty then #[dt] else s.dtoverfac
  let v := (List.range i).foldl (fun v _ =>
    if v.size < i then v.push (divUp (mulUp (v.back?.getD zero) dt) (ratUp ((v.size + 1 : ℕ) : ℚ)))
    else v) v0
  set { T with steps := T.steps.set! e { s with dtoverfac := v } }
  pure (v.getD (i - 1) zero)

/-- `e^{A dt}` from the input, the first one of exactly this step size. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_expmFloat (expm : List (𝕋 × LinearSys.Dense 𝕋)) (dt : 𝕋) :
    Except String (LinearSys.Dense 𝕋) :=
  match expm.find? fun (d, _) => le d dt && le dt d with
  | some (_, E) => pure E
  | none => throw "taylorLinSys: e^{A dt} of a step size is not in `expm`"

/-- `e^{A dt}`, from the input and kept if the entry has none. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_eAdtFloat (expm : List (𝕋 × LinearSys.Dense 𝕋)) (dt : 𝕋) :
    TaylorM (LinearSys.Dense 𝕋) := do
  let e ← step_entryFloat dt
  let T ← get
  let s := T.steps.getD e ⟨dt, #[], none, none, none⟩
  match s.eAdt with
  | some E => pure E
  | none =>
    let E ← StateT.lift (step_expmFloat expm dt)
    set { T with steps := T.steps.set! e { s with eAdt := some E } }
    pure E

/-- `e^{A dt}` if it is cached (`read_e_adt`). -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_readEAdtFloat (dt : 𝕋) : TaylorM (LinearSys.Dense 𝕋) := do
  let T ← get
  match (step_findFloat T dt).bind fun i => (T.steps.getD i ⟨dt, #[], none, none, none⟩).eAdt with
  | some E => pure E
  | none => throw "taylorLinSys: e^{A dt} is read before it is cached"

/-- `insert_e_adt`: a value computed elsewhere becomes the entry's `e^{A dt}`. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_insertEAdtFloat (dt : 𝕋) (E : LinearSys.Dense 𝕋) : TaylorM Unit := do
  let e ← step_entryFloat dt
  modify fun T => { T with steps := T.steps.modify e fun s => { s with eAdt := some E } }

/-- `A⁻¹` on first use, `none` if `A` is singular. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_ainvFloat : TaylorM (Option (LinearSys.Dense 𝕋)) := do
  let T ← get
  match T.inv with
  | some r => pure r
  | none =>
    let r := LinearSys.InverseGaussJordan.step_inverseFloat T.A
    set { T with inv := some r }
    pure r

/-- Whether `a ≤ b` everywhere: the row maxima of `a - b` (NaN first), their `std::max` from
`-∞`, at most 0. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_allLeFloat (a b : LinearSys.Dense 𝕋) : Bool :=
  let D := LinearSys.Dense.step_subFloat a b
  let rowMax := fun i => (List.range D.c).foldl (fun best l =>
    let v := LinearSys.Dense.step_atFloat D i l
    if l = 0 then v
    else if !ToRat.isNaN best && (ltStrict best v || ToRat.isNaN v) then v else best) zero
  let m := (List.range D.r).foldl (fun m i =>
    if ltStrict m (rowMax i) then rowMax i else m) (neg (divUp one zero))
  le m zero

/-- The sums of the correction matrix from `η = 2` on; `none` if `η = last` is reached. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_correctionFloat (weights : Array 𝕋) (dt : 𝕋) (shift last : ℕ) :
    TaylorM (Option (LinearSys.Dense 𝕋 × LinearSys.Dense 𝕋)) := do
  let T ← get
  let Z := LinearSys.Dense.step_zerosFloat T.A.r T.A.c
  let eps : 𝕋 := ratUp ((1 : ℚ) / 2 ^ 52)
  let rec go (sumPos sumNeg : LinearSys.Dense 𝕋) (eta : ℕ) :
      ℕ → TaylorM (Option (LinearSys.Dense 𝕋 × LinearSys.Dense 𝕋))
    | 0 => pure none
    | fuel + 1 => do
      -- the weighted positive and negative parts of the power
      let factor := mulUp (weights.getD (eta - 2) zero) (← step_dtoverfacFloat dt eta)
      let P ← step_powerFloat (eta - shift)
      let addPos := LinearSys.Dense.step_scaleFloat
        (LinearSys.Dense.step_mapFloat P fun x => LinearSys.Dense.step_maxFloat x zero) factor
      let addNeg := LinearSys.Dense.step_scaleFloat
        (LinearSys.Dense.step_mapFloat P fun x => LinearSys.Dense.step_minFloat x zero) factor
      -- converged when the term changes neither sum; else the next term
      if step_allLeFloat addNeg (LinearSys.Dense.step_scaleFloat sumPos eps) &&
          step_allLeFloat (LinearSys.Dense.step_scaleFloat sumNeg eps) addPos then
        pure (some (sumNeg, sumPos))
      else if eta = last then pure none
      else
        let sumPos' := LinearSys.Dense.step_addFloat sumPos addNeg
        let sumNeg' := LinearSys.Dense.step_addFloat sumNeg addPos
        go sumPos' sumNeg' (eta + 1) fuel
  go Z Z 2 last

/-- CORA.cpp's `TaylorLinSys::F` (`input = false`, last term 75) and `G` (`input`, last term 76):
the matrix of the entry of `dt` if it has one, else the sums, kept unless they did not converge. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_correctionCachedFloat (weights : Array 𝕋) (dt : 𝕋) (input : Bool) :
    TaylorM (Option (LinearSys.Dense 𝕋 × LinearSys.Dense 𝕋)) := do
  -- 1. the matrix of a step size computed before
  let T ← get
  let kept := (LinearSys.TaylorLinSys.step_findFloat T dt).bind fun i =>
    let s := T.steps.getD i ⟨dt, #[], none, none, none⟩
    if input then s.G else s.F
  if kept.isSome then return kept
  -- 2. the sums of the powers A^(eta - shift)
  let sums ← LinearSys.TaylorLinSys.step_correctionFloat weights dt (if input then 1 else 0)
    (if input then 76 else 75)
  -- 3. no matrix is kept without convergence
  let some S := sums | return none
  -- 4. the matrix is kept in the entry of the step size
  let e ← LinearSys.TaylorLinSys.step_entryFloat dt
  modify fun T => { T with steps := T.steps.modify e fun s =>
    if input then { s with G := some S } else { s with F := some S } }
  -- 5. the matrix
  return some S

end LinearSys.TaylorLinSys


namespace LinearSys.ReachAdaptiveTuning


/-- Entry `[k][i]` of a list of the bookkeeping, zero if missing. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_atErrFloat (l : List (List 𝕋)) (k i : ℕ) : 𝕋 := (l.getD k []).getD i zero

/-- `l` with entry `k` set to `v`, grown by `d` as a vector is resized. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_setListFloat {α : Type} (l : List α) (k : ℕ) (d v : α) : List α :=
  (l ++ List.replicate (k + 1 - l.length) d).set k v

/-- `l` with entry `[k][i]` set to `v`, grown by `d`. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_putErrFloat {α : Type} (l : List (List α)) (k i : ℕ) (d v : α) : List (List α) :=
  step_setListFloat l k [] (step_setListFloat (l.getD k []) i d v)


/-- The double `m 2^-e`, exactly. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_litFloat (m e : ℕ) : 𝕋 := ratUp ((m : ℚ) / 2 ^ e)

/-- `a == b`, the machine's equality where `le` is its order. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_eqFloat (a b : 𝕋) : Bool := le a b && le b a

/-- `std::min(a, b)`: `b < a ? b : a`. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_min2Float (a b : 𝕋) : 𝕋 := if ltStrict b a then b else a

/-- `std::max(a, b)`: `a < b ? b : a`. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_max2Float (a b : 𝕋) : 𝕋 := if ltStrict a b then b else a

/-- `2 x`. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_twiceFloat (x : 𝕋) : 𝕋 := mulUp (addUp one one) x

/-- An empty save entry, read where CORA.cpp reads one that must exist. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_noEntryFloat : LinearSys.AdaptiveSaved 𝕋 :=
  ⟨zero, false, zero, none, none, none, none, none, none⟩

/-- A cache operation inside the run. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_taylorFloat {α : Type} (x : TaylorM α) : RunM α := do
  let s ← get
  let (a, T) ← StateT.lift (x.run s.taylor)
  set { s with taylor := T }
  pure a

/-- A method of the bookkeeping inside the run; its refusal is CORA.cpp's `special_error`. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_eventFloat (p : ℕ) (e : LinearSys.LinErrorBound.Event 𝕋) :
    RunM (LinearSys.LinErrorBound.Output 𝕋) := do
  let s ← get
  match LinearSys.linErrorBoundFloat p s.errs e with
  | some (b, o) => set { s with errs := b }; pure o
  | none => throw "special_error: the fit of the approximation functions is ill-conditioned"

/-- Entry `i` of a list of trials set to `v`, the list grown. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_setAtFloat {α : Type} (a : Array (Option α)) (i : ℕ) (v : α) : Array (Option α) :=
  (a ++ Array.replicate (i + 1 - a.size) none).set! i (some v)

/-- The sum of all entries from the right, from zero. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_sumAllFloat (D : LinearSys.Dense 𝕋) : 𝕋 := D.d.foldr addUp zero

/-- Whether the constant input is not zero. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_isuFloat (P : LinearSys.AdaptiveProblem 𝕋) : Bool :=
  !step_eqFloat (step_sumAllFloat (step_absFloat P.u)) zero

/-- MATLAB's `vecnorm(sum(abs(M), 2))`. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_rowSumNormFloat (p : ℕ) (M : LinearSys.Dense 𝕋) : 𝕋 :=
  step_vecnormFloat p (step_absSumFloat M).d

/-- `M Z`: the center as a row times `Mᵀ`, the generator rows times `Mᵀ`. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_linearMapFloat (Z : LinearSys.RowZonotope 𝕋) (M : LinearSys.Dense 𝕋) :
    LinearSys.RowZonotope 𝕋 :=
  let Mt := step_transposeFloat M
  ⟨(LinearSys.Dense.step_matmulFloat ⟨1, Z.c.size, Z.c⟩ Mt).d, Z.G.step_matmulFloat Mt⟩

/-- `Z + v`: the center shifted. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_plusFloat (Z : LinearSys.RowZonotope 𝕋) (v : Array 𝕋) : LinearSys.RowZonotope 𝕋 :=
  ⟨(Array.range Z.c.size).map fun i => addUp (Z.c.getD i zero) (v.getD i zero), Z.G⟩

/-- The linear combination of `Z₁` and `Z₂` of equal shapes: center `(c₁ + c₂)/2`, generators
`(G₁ + G₂)/2`, `(G₁ - G₂)/2` and `(c₁ - c₂)/2`. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_linCombFloat (Z₁ Z₂ : LinearSys.RowZonotope 𝕋) : LinearSys.RowZonotope 𝕋 :=
  let h : 𝕋 := step_litFloat 1 1
  let c₁ := step_colFloat Z₁.c
  let c₂ := step_colFloat Z₂.c
  let shift := step_transposeFloat (step_scaleFloat (step_subFloat c₁ c₂) h)
  ⟨(step_scaleFloat (step_addFloat c₁ c₂) h).d,
    step_vcatFloat (step_vcatFloat (step_scaleFloat (step_addFloat Z₁.G Z₂.G) h)
      (step_scaleFloat (step_subFloat Z₁.G Z₂.G) h)) shift⟩

/-- The output map of a center, `C c`. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_mapCFloat (P : LinearSys.AdaptiveProblem 𝕋) (c : Array 𝕋) : Array 𝕋 :=
  match P.C with
  | some C => (C.step_matmulFloat (step_colFloat c)).d
  | none => c

/-- The output map of generator rows, `G Cᵀ`. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_mapRowsFloat (P : LinearSys.AdaptiveProblem 𝕋) (G : LinearSys.Dense 𝕋) :
    LinearSys.Dense 𝕋 :=
  match P.C with
  | some C => G.step_matmulFloat (step_transposeFloat C)
  | none => G

/-- The particular solution of the constant input over `dt`: `A⁻¹ (e^{A dt} - I) u`, or the
Taylor series until a term no longer changes the sum. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_particularConstantFloat (P : LinearSys.AdaptiveProblem 𝕋) (dt : 𝕋) :
    RunM (LinearSys.Dense 𝕋) := do
  let A := (← get).taylor.A
  let eps : 𝕋 := step_litFloat 1 52
  if !step_isuFloat P then return step_zerosFloat P.u.r P.u.c
  if let some Ainv ← step_taylorFloat LinearSys.TaylorLinSys.step_ainvFloat then
    let E ← step_taylorFloat (LinearSys.TaylorLinSys.step_eAdtFloat P.expm dt)
    return Ainv.step_matmulFloat ((step_subFloat E (step_eyeFloat A.r)).step_matmulFloat P.u)
  let mut Asum := step_scaleFloat (step_eyeFloat A.r) dt
  for eta in List.range' 1 75 do
    let Ap ← step_taylorFloat (LinearSys.TaylorLinSys.step_powerFloat eta)
    let add := step_scaleFloat Ap
      (← step_taylorFloat (LinearSys.TaylorLinSys.step_dtoverfacFloat dt (eta + 1)))
    let pairs := add.d.zip Asum.d
    let maxAbs := pairs.foldl (fun m (a, _) => step_max2Float m (absolute a)) zero
    let small := pairs.all fun (a, s) => le (absolute a) (mulUp eps (absolute s))
    -- too large a step size diverges: no convergence after 75 terms
    if le (divUp one zero) maxAbs || eta = 75 then
      throw "special_error: the particular solution of u diverges"
    if small then break
    Asum := step_addFloat Asum add
  return Asum.step_matmulFloat P.u

/-- The particular solution of the input set over `dt`: `dt GU`, the later terms side by side,
and the sum of their matrices; `none` if the series has not converged by its 75th term. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_puFloat (P : LinearSys.AdaptiveProblem 𝕋) (dt : 𝕋) :
    RunM (Option (LinearSys.Dense 𝕋 × LinearSys.Dense 𝕋 × LinearSys.Dense 𝕋)) := do
  let A := (← get).taylor.A
  let eps : 𝕋 := step_litFloat 1 52
  let Gz := step_scaleFloat P.GU dt
  let mut diag := (step_absSumFloat Gz).d
  let mut parts : Array (LinearSys.Dense 𝕋) := #[]
  let mut As := step_zerosFloat A.r A.c
  for eta in List.range' 1 75 do
    let Ap ← step_taylorFloat (LinearSys.TaylorLinSys.step_powerFloat eta)
    let add := step_scaleFloat Ap
      (← step_taylorFloat (LinearSys.TaylorLinSys.step_dtoverfacFloat dt (eta + 1)))
    let addG := add.step_matmulFloat P.GU
    let addDiag := (step_absSumFloat addG).d
    -- a step size that is too large converges too late
    if eta = 75 then return none
    let stop := (addDiag.zip diag).all fun (a, d) => le (absolute a) (mulUp eps (absolute d))
    diag := (addDiag.zip diag).map fun (a, d) => addUp d a
    As := step_addFloat As add
    parts := parts.push addG
    if stop then
      return some (Gz, parts.foldl step_hcatFloat ⟨A.r, 0, #[]⟩, As)
  return none

/-- Propagates the particular solution of the input set by the step and reduces its generators
of smallest girard metric within the bound; the error of the reduction. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_reduceFloat (p : ℕ) (PUzero PUinf : LinearSys.Dense 𝕋) (bound : 𝕋) : RunM 𝕋 := do
  let s ← get
  let n := s.taylor.A.r
  let E ← step_taylorFloat (LinearSys.TaylorLinSys.step_readEAdtFloat s.t)
  -- the later terms are always boxed
  let mut Ginf := step_addFloat s.Ginf (step_absSumFloat (E.step_matmulFloat PUinf))
  -- the new part e^{A tk} PU_zero, its axis-aligned generators boxed
  let G := E.step_matmulFloat PUzero
  let mut boxAxis := Array.replicate n (zero : 𝕋)
  let mut Gzero := s.Gzero
  let mut Ghat := s.Ghat
  let mut girard := s.girard
  for j in List.range G.c do
    -- the girard metric of the column; a zero metric goes to the box
    let col := (Array.range n).map fun i => step_atFloat G i j
    let sumAbs := col.foldl (fun a x => addUp a (absolute x)) zero
    let (maxAbs, maxIdx) := (List.range n).foldl (fun (m, at_) i =>
      if ltStrict m (absolute (col.getD i zero)) then (absolute (col.getD i zero), i)
      else (m, at_)) (zero, 0)
    let g := subUp sumAbs maxAbs
    if step_eqFloat g zero then
      boxAxis := (boxAxis.zip col).map fun (b, x) => addUp b (absolute x)
    else
      Gzero := Gzero.push col
      Ghat := Ghat.push ((Array.range n).map fun i =>
        subUp (absolute (col.getD i zero)) (if i = maxIdx then maxAbs else zero))
      girard := girard.push g
  Ginf := step_addFloat Ginf (step_colFloat boxAxis)
  modify fun s => { s with Ginf, Gzero, Ghat, girard }
  -- the first bound: the generator of smallest girard metric alone
  if girard.isEmpty then return zero
  let minIdx := (List.range girard.size).foldl (fun b i =>
    if ltStrict (girard.getD i zero) (girard.getD b zero) then i else b) 0
  if ltStrict bound (step_twiceFloat (step_vecnormFloat p (Ghat.getD minIdx #[]))) then
    return zero
  -- the generators of smallest metric while the error stays within the bound
  let order := (List.range girard.size).mergeSort fun a b =>
    !ltStrict (girard.getD b zero) (girard.getD a zero)
  let mut sumTemp := Array.replicate n (zero : 𝕋)
  let mut errRed : 𝕋 := zero
  let mut redIdx := girard.size
  for (o, j) in order.zipIdx do
    sumTemp := (sumTemp.zip (Ghat.getD o #[])).map fun (a, x) => addUp a x
    let omega := step_twiceFloat (step_vecnormFloat p sumTemp)
    if ltStrict bound omega then
      redIdx := j
      break
    errRed := omega
  -- the reduced generators become part of the box
  let reduced := order.take redIdx
  let boxRed := reduced.foldl (fun b o =>
    (b.zip (Gzero.getD o #[])).map fun (a, x) => addUp a (absolute x)) (Array.replicate n zero)
  let keep := (List.range girard.size).filter fun j => !reduced.contains j
  let pickKept := fun {α : Type} (a : Array α) (d : α) => (keep.map fun j => a.getD j d).toArray
  modify fun s => { s with
    Ginf := step_addFloat Ginf (step_colFloat boxRed)
    Gzero := pickKept Gzero #[], Ghat := pickKept Ghat #[], girard := pickKept girard zero }
  return errRed

/-- The center `(inf + sup)/2` of an interval matrix, NaN where infinite. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_centerFloat (I : LinearSys.Dense 𝕋 × LinearSys.Dense 𝕋) : LinearSys.Dense 𝕋 :=
  step_mapFloat (step_scaleFloat (step_addFloat I.1 I.2) (step_litFloat 1 1)) fun x =>
    if le (divUp one zero) x || le x (neg (divUp one zero)) then divUp zero zero else x

/-- The curvature error of the state, `2 ‖box‖` of the box of `F startset`, with its center and
radii. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_epsFFloat (p : ℕ) (F : LinearSys.Dense 𝕋 × LinearSys.Dense 𝕋)
    (Z : LinearSys.RowZonotope 𝕋) : 𝕋 × LinearSys.Dense 𝕋 × LinearSys.Dense 𝕋 :=
  let Fc := step_centerFloat F
  let Frad := step_scaleFloat (step_subFloat F.2 F.1) (step_litFloat 1 1)
  let boxC := Fc.step_matmulFloat (step_colFloat Z.c)
  let radPart := Frad.step_matmulFloat
    (step_colSumsFloat (step_absFloat (step_vcatFloat ⟨1, Z.c.size, Z.c⟩ Z.G)))
  let boxG := step_addFloat
    (step_colSumsFloat (step_absFloat (Z.G.step_matmulFloat (step_transposeFloat Fc)))) radPart
  (step_twiceFloat (step_vecnormFloat p (step_addFloat boxG (step_absFloat boxC)).d), boxC, boxG)

/-- The curvature error of the input, `2 ‖box‖` of the box of `G u`, with its center and radii. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_epsGFloat (p : ℕ) (G : LinearSys.Dense 𝕋 × LinearSys.Dense 𝕋) (u : LinearSys.Dense 𝕋) :
    𝕋 × LinearSys.Dense 𝕋 × LinearSys.Dense 𝕋 :=
  let Gc := (step_centerFloat G).step_matmulFloat u
  let Gbox := (step_scaleFloat (step_subFloat G.2 G.1) (step_litFloat 1 1)).step_matmulFloat
    (step_absFloat u)
  (step_twiceFloat (step_vecnormFloat p (step_addFloat Gbox (step_absFloat Gc)).d), Gc, Gbox)

/-- The index (from 1, 0 for none) of a saved step size within `tol` of `dt`. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_savedIdxFloat (save : LinearSys.AdaptiveSave 𝕋) (dt tol : 𝕋) : ℕ :=
  match save.entries.findIdx? fun e => ltStrict (absolute (subUp e.timeStep dt)) tol with
  | some i => i + 1
  | none => 0

/-- Sets entry `[k][kIter]` of a list of the bookkeeping, chosen by `f`, to `v`. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_setErrFloat (f : LinearSys.LinErrorBound 𝕋 → List (List 𝕋))
    (g : LinearSys.LinErrorBound 𝕋 → List (List 𝕋) → LinearSys.LinErrorBound 𝕋)
    (k kIter : ℕ) (v : 𝕋) : RunM Unit :=
  modify fun s => { s with errs := g s.errs (step_putErrFloat (f s.errs) k kIter zero v) }

/-- Sets trial `kIter` of a list of trials, chosen by `f`, to `v`. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_setTrialFloat (f : LinearSys.AdaptiveTrials 𝕋 → Array (Option (LinearSys.Dense 𝕋)))
    (g : LinearSys.AdaptiveTrials 𝕋 → Array (Option (LinearSys.Dense 𝕋)) →
      LinearSys.AdaptiveTrials 𝕋) (kIter : ℕ) (v : LinearSys.Dense 𝕋) : RunM Unit :=
  modify fun s => { s with trials := g s.trials (step_setAtFloat (f s.trials) kIter v) }

/-- The accumulating error of trial `kIter`: the particular solution of the input set over `dt`,
computed or read from the save data entry `idx`; `false` if its series diverges. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_accErrorFloat (p : ℕ) (P : LinearSys.AdaptiveProblem 𝕋) (k kIter : ℕ) (dt : 𝕋)
    (idx : ℕ) (EAt : LinearSys.Dense 𝕋) : RunM Bool := do
  let setPU := step_setErrFloat (·.idvPUtkplus1) (fun b l => { b with idvPUtkplus1 := l }) k kIter
  let (Gi, As) ← if idx = 0 then do
      let some (Gz, Gi, As) ← step_puFloat P dt | return false
      step_setTrialFloat (·.PUzero) (fun T a => { T with PUzero := a }) kIter Gz
      pure (Gi, As)
    else do
      let e := (← get).save.entries.getD (idx - 1) step_noEntryFloat
      let (some Gi, some As) := (e.PUinf, e.PUAsum)
        | throw "report_to_dev: the save data of a step size has no particular solution"
      pure (Gi, As)
  step_setTrialFloat (·.PUinf) (fun T a => { T with PUinf := a }) kIter Gi
  step_setTrialFloat (·.PUAsum) (fun T a => { T with PUAsum := a }) kIter As
  -- the Hausdorff distance between the exact particular solution and the computed one
  setPU (addUp (step_rowSumNormFloat p ((EAt.step_matmulFloat As).step_matmulFloat P.GU))
    (step_rowSumNormFloat p (EAt.step_matmulFloat Gi)))
  if idx ≠ 0 then
    step_setTrialFloat (·.PUzero) (fun T a => { T with PUzero := a }) kIter
      (step_scaleFloat P.GU dt)
  return true

/-- The curvature error of the input of trial `kIter`: computed, or read from the save data entry
`idx` of a step computed in full. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_inputCurvatureFloat (p : ℕ) (P : LinearSys.AdaptiveProblem 𝕋) (k kIter : ℕ)
    (G : LinearSys.Dense 𝕋 × LinearSys.Dense 𝕋) (idx : ℕ) : RunM Unit := do
  let e := (← get).save.entries.getD (idx - 1) step_noEntryFloat
  let (eG, c, g) ← if idx > 0 && e.fullcomp then
      match e.GuC, e.GuG with
      | some c, some g => pure (e.eG, c, g)
      | _, _ => throw "report_to_dev: the save data of a full step has no input curvature"
    else pure (step_epsGFloat p G P.u)
  step_setTrialFloat (·.GuC) (fun T a => { T with GuC := a }) kIter c
  step_setTrialFloat (·.GuG) (fun T a => { T with GuG := a }) kIter g
  step_setErrFloat (·.idvG) (fun b l => { b with idvG := l }) k kIter eG

/-- The non-accumulating errors of trial `kIter` of a step computed in full: the linear
combination, the curvature of the state and of the input, the time dependency of the input's
solution, and their sum; `false` if a correction matrix does not converge. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_nonaccErrorFloat (p : ℕ) (P : LinearSys.AdaptiveProblem 𝕋) (k kIter : ℕ) (dt : 𝕋)
    (idx : ℕ) (EAdt EAt : LinearSys.Dense 𝕋) : RunM Bool := do
  let set_ := fun f g => step_setErrFloat (𝕋 := 𝕋) f g k kIter
  let s ← get
  let n := s.taylor.A.r
  -- the linear combination
  let Gminus := (step_subFloat EAdt (step_eyeFloat n)).step_matmulFloat
    (step_transposeFloat s.startset.G)
  set_ (·.idvLinComb) (fun b l => { b with idvLinComb := l })
    (mulUp (sqrtUp p (ratUp (Gminus.c : ℚ))) (LinearSys.Norm2Jacobi.step_norm2Float p Gminus))
  -- the curvature of the state
  let some F ←
      step_taylorFloat (LinearSys.TaylorLinSys.step_correctionCachedFloat P.weights dt false)
    | return false
  let (eF, boxC, boxG) := step_epsFFloat p F s.startset
  step_setTrialFloat (·.boxFc) (fun T a => { T with boxFc := a }) kIter boxC
  step_setTrialFloat (·.boxFg) (fun T a => { T with boxFg := a }) kIter boxG
  set_ (·.idvF) (fun b l => { b with idvF := l }) eF
  -- the curvature of the input
  let Z := step_zerosFloat n 1
  step_setTrialFloat (·.GuC) (fun T a => { T with GuC := a }) kIter Z
  step_setTrialFloat (·.GuG) (fun T a => { T with GuG := a }) kIter Z
  if !step_isuFloat P then set_ (·.idvG) (fun b l => { b with idvG := l }) zero
  else
    let some G ←
        step_taylorFloat (LinearSys.TaylorLinSys.step_correctionCachedFloat P.weights dt true)
      | return false
    step_inputCurvatureFloat p P k kIter G idx
  -- the time dependency lost by adding the particular solution: e^{A tk} PU
  let T := (← get).trials
  let PUz := (T.PUzero.getD kIter none).getD Z
  let PUi := (T.PUinf.getD kIter none).getD Z
  set_ (·.idvPUtauk) (fun b l => { b with idvPUtauk := l }) (if P.GU.c = 0 then zero else
    step_vecnormFloat p (step_addFloat (step_absSumFloat (EAt.step_matmulFloat PUz))
      (step_absSumFloat (EAt.step_matmulFloat PUi))).d)
  let b := (← get).errs
  let at_ := fun l => step_atErrFloat l k kIter
  set_ (·.seqNonacc) (fun b l => { b with seqNonacc := l })
    (addUp (addUp (addUp (at_ b.idvLinComb) (at_ b.idvPUtauk)) (at_ b.idvF)) (at_ b.idvG))
  return true

/-- All errors of the trial step size `dt` and their sets; `false` if a Taylor sum diverges. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_errorsFloat (p : ℕ) (P : LinearSys.AdaptiveProblem 𝕋) (k kIter : ℕ) (fullcomp : Bool)
    (t dt : 𝕋) (idx : ℕ) : RunM Bool := do
  let nan : 𝕋 := divUp zero zero
  let n := (← get).taylor.A.r
  let EAdt ← step_taylorFloat (LinearSys.TaylorLinSys.step_eAdtFloat P.expm dt)
  let EAt ← if P.GU.c > 0 then step_taylorFloat (LinearSys.TaylorLinSys.step_eAdtFloat P.expm t)
    else pure (step_zerosFloat n n)
  let set_ := fun f g => step_setErrFloat (𝕋 := 𝕋) f g k kIter
  -- 1. the accumulating error: the particular solution of the input set
  if P.GU.c = 0 then set_ (·.idvPUtkplus1) (fun b l => { b with idvPUtkplus1 := l }) zero
  else if !(← step_accErrorFloat p P k kIter dt idx EAt) then return false
  -- 2. the non-accumulating errors: NaN unless the step is computed in full
  set_ (·.idvF) (fun b l => { b with idvF := l }) nan
  set_ (·.idvG) (fun b l => { b with idvG := l }) nan
  set_ (·.idvLinComb) (fun b l => { b with idvLinComb := l }) nan
  set_ (·.idvPUtauk) (fun b l => { b with idvPUtauk := l }) nan
  set_ (·.seqNonacc) (fun b l => { b with seqNonacc := l }) nan
  if fullcomp then
    if !(← step_nonaccErrorFloat p P k kIter dt idx EAdt EAt) then return false
  -- 3. the accumulating error of this step
  let b := (← get).errs
  set_ (·.stepAcc) (fun b l => { b with stepAcc := l })
    (step_atErrFloat b.idvPUtkplus1 k kIter)
  return true

/-- The step size adjusted to one used before: the largest in `(factor dt, dt)`, else between two
used ones their midpoint; at most `maxDt`. With the index (from 1, 0 for none). -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_adjustTimeStepFloat (save : LinearSys.AdaptiveSave 𝕋) (k : ℕ) (dt : 𝕋) (isU : Bool)
    (maxDt : 𝕋) : 𝕋 × ℕ :=
  let ts := save.entries.map (·.timeStep)
  let factor : 𝕋 := if k = 0 then step_litFloat 4278419646001971 52
    else if isU then step_litFloat 3 2 else step_litFloat 3602879701896397 52
  let best := (List.range ts.size).foldl (fun b i =>
    let v := ts.getD i zero
    if ltStrict v dt && ltStrict (mulUp factor dt) v &&
        (b = 0 || ltStrict (ts.getD (b - 1) zero) v) then i + 1 else b) 0
  -- no stored step fits: between the nearest smaller and larger ones
  let (dt, idx) :=
    if best = 0 then
      let inf : 𝕋 := divUp one zero
      let allGe := ts.all fun v => le v dt
      let allLe := ts.all fun v => le dt v
      let ub := ts.foldl (fun u v => if le dt v then step_min2Float u v else u) inf
      let lb := ts.foldl (fun l v => if le v dt then step_max2Float l v else l) (neg inf)
      ((if !(allGe || allLe) then addUp lb (mulUp (step_litFloat 1 1) (subUp ub lb)) else dt), 0)
    else (ts.getD (best - 1) zero, best)
  -- the maximum admissible step size may not be exceeded
  let round : 𝕋 := step_litFloat 6338253001141147 99
  if ltStrict maxDt dt then (maxDt, step_savedIdxFloat save maxDt round)
  else (dt, idx)

/-- Saves the values of trial `kIter` for its step size; the index (from 1). -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_savedataFloat (P : LinearSys.AdaptiveProblem 𝕋) (kIter : ℕ) (fullcomp : Bool) (k : ℕ)
    (dt : 𝕋) : RunM ℕ := do
  let s ← get
  let nan : 𝕋 := divUp zero zero
  let found := step_savedIdxFloat s.save dt (step_litFloat 6338253001141147 99)
  let entries := if found ≠ 0 then s.save.entries
    else s.save.entries.push ⟨dt, false, nan, none, none, none, none, none, none⟩
  let i := if found ≠ 0 then found - 1 else s.save.entries.size
  -- the trial's values, the full ones only if it computed them
  let T := s.trials
  let get_ := fun (a : Array (Option (LinearSys.Dense 𝕋))) => a.getD kIter none
  let entries := entries.modify i fun e =>
    let e := { e with timeStep := dt, fullcomp }
    let eG := step_atErrFloat s.errs.idvG k kIter
    let e := if fullcomp then { e with GuC := get_ T.GuC, GuG := get_ T.GuG, eG }
      else { e with GuC := none, GuG := none, eG := nan }
    if P.GU.c > 0 then
      { e with PUzero := get_ T.PUzero, PUinf := get_ T.PUinf, PUAsum := get_ T.PUAsum }
    else { e with PUzero := none, PUinf := none, PUAsum := none }
  set { s with save := { s.save with entries } }
  return i + 1

/-- After a trial whose errors were computed: the step size saved, the bookkeeping updated, and
the trial chosen if both errors are ok and, unless at the maximum step, close to their bounds. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_judgeFloat (p : ℕ) (P : LinearSys.AdaptiveProblem 𝕋) (fc : Bool) (maxDt : 𝕋)
    (kIter : ℕ) (idxs : Array ℕ) : RunM (Array ℕ × Bool) := do
  let s ← get
  let (k, dt) := (s.k, s.timeStep)
  -- new step sizes are saved for later steps and runs
  let i := idxs.getD kIter 0
  let idxs ← if i = 0 || fc != (s.save.entries.getD (i - 1) step_noEntryFloat).fullcomp then
    pure (idxs.set! kIter (← step_savedataFloat P kIter fc k dt)) else pure idxs
  let _ ← step_eventFloat p (.updateCoefficientsApproxFun k kIter fc)
  let b := (← get).errs
  let at_ := fun l => step_atErrFloat l k kIter
  let accOk := ltStrict (at_ b.stepAcc) (at_ b.boundAcc)
  let nonaccOk := ltStrict (at_ b.seqNonacc) (at_ b.boundRem) || !fc
  let boundAccOk := step_putErrFloat b.boundAccOk k kIter false accOk
  let boundNonaccOk := step_putErrFloat b.boundNonaccOk k kIter false nonaccOk
  modify fun s => { s with errs := { s.errs with boundAccOk, boundNonaccOk } }
  let _ ← step_eventFloat p (.updateBisection k kIter (P.GU.c > 0) dt)
  let b := (← get).errs
  -- suitable if both errors are ok and, unless at the maximum step, close to the bound
  if !(accOk && (!fc || nonaccOk)) then return (idxs, false)
  if ltStrict (absolute (subUp dt maxDt)) (step_litFloat 4951760157141521 92) then
    return (idxs, true)
  let nine : 𝕋 := step_litFloat 8106479329266893 53
  let accClose := ltStrict (mulUp nine (at_ b.boundAcc)) (at_ b.stepAcc)
  let remClose := ltStrict (mulUp nine (at_ b.boundRem))
    (subUp (addUp (at_ b.stepAcc) (at_ b.seqNonacc)) (at_ b.idvPUtkplus1))
  return (idxs, accClose || (fc && remClose))

/-- The trial step sizes of the step until both errors are ok: the chosen trial and the indices of
the trials' step sizes in the save data. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_chooseFloat (p : ℕ) (P : LinearSys.AdaptiveProblem 𝕋) (fc : Bool) (maxDt : 𝕋) :
    RunM (ℕ × Array ℕ) := do
  let isU := P.GU.c > 0
  let clear := modify (σ := LinearSys.AdaptiveRun 𝕋) fun s =>
    { s with trials := ⟨#[], #[], #[], #[], #[], #[], #[]⟩ }
  clear
  let mut kIter := 0
  let mut idxs : Array ℕ := #[]
  for _ in List.range 100000 do
    let s ← get
    let (k, t, dt) := (s.k, s.t, s.timeStep)
    let _ ← step_eventFloat p (.nextBounds dt t k kIter)
    idxs := (idxs ++ Array.replicate (kIter + 1 - idxs.size) 0).set! kIter
      (step_savedIdxFloat (← get).save dt (step_litFloat 4835703278458517 82))
    if !(← step_errorsFloat p P k kIter fc t dt (idxs.getD kIter 0)) then
      -- a Taylor sum diverged: a smaller step size, or the last one that worked
      if kIter = 0 then
        modify fun s => { s with timeStep := mulUp dt (step_litFloat 3602879701896397 55) }
        clear
        continue
      let prev := idxs.getD (kIter - 1) 0
      let chosen := ((List.range (kIter + 1)).find? fun q => idxs.getD q 0 = prev).getD 0
      let e := (← get).save.entries.getD (idxs.getD chosen 0 - 1) step_noEntryFloat
      modify fun s => { s with timeStep := e.timeStep }
      return (chosen, idxs)
    let (idxs', done) ← step_judgeFloat p P fc maxDt kIter idxs
    idxs := idxs'
    if done then return (kIter, idxs)
    -- the step size of both bounds, adjusted to ones used before
    let .timeStep dt' ← step_eventFloat p (.estimateTimeStepSize t k kIter fc dt maxDt isU)
      | throw "report_to_dev: estimateTimeStepSize gives a step size"
    let (dt', next) := step_adjustTimeStepFloat (← get).save k dt' isU maxDt
    modify fun s => { s with timeStep := dt' }
    idxs := (idxs ++ Array.replicate (kIter + 2 - idxs.size) 0).set! (kIter + 1) next
    -- a trial of that step size that was ok before is taken
    let b := (← get).errs
    let okAt := fun q => (b.boundAccOk.getD k []).getD q false &&
      (!fc || (b.boundNonaccOk.getD k []).getD q false)
    if let some q := (List.range (kIter + 1)).find? fun q => idxs.getD q 0 = next && okAt q then
      return (q, idxs)
    kIter := kIter + 1
  throw "report_to_dev: no trial step size was chosen"

/-- The share of the error for the reduction of the input's particular solution: none without
input generators, the saved share, or the share from `e^{A tFinal/100}`, then saved. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_reductionShareFloat (p : ℕ) (P : LinearSys.AdaptiveProblem 𝕋) : RunM Unit := do
  let s ← get
  let n := s.taylor.A.r
  if P.GU.c = 0 then
    set { s with
      errs := { s.errs with boundRedMax := zero }, save := { s.save with redPerc := some zero } }
  else match s.save.redPerc with
    | some r => set { s with errs := { s.errs with boundRedMax := mulUp s.errs.emax r } }
    | none =>
      let E ← StateT.lift (LinearSys.TaylorLinSys.step_expmFloat P.expm
        (divUp s.tFinal (ratUp (100 : ℚ))))
      let toMat := fun (D : LinearSys.Dense 𝕋) (r c : ℕ) =>
        (fun i j => step_atFloat D i.val j.val : Mat 𝕋 r c)
      let _ ← step_eventFloat p (.computeErrorBoundReduction (toMat E n n) (toMat P.GU n P.GU.c))
      modify fun s =>
        { s with save := { s.save with redPerc := some (divUp s.errs.boundRedMax s.errs.emax) } }

/-- The run from the initial set: the unverified times, the horizon, the error bounds and the
share of the reduction, and the output set of the initial set. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_initFloat (p : ℕ) (P : LinearSys.AdaptiveProblem 𝕋)
    (specTimes : List (List (𝕋 × 𝕋))) (error : 𝕋) (verify : Bool)
    (taylor : LinearSys.TaylorCache 𝕋) (save : LinearSys.AdaptiveSave 𝕋) :
    Except String (LinearSys.AdaptiveRun 𝕋) := do
  let n := taylor.A.r
  let unsat := if verify then LinearSys.VerifyTimeSwitch.step_unifyFloat specTimes else #[]
  if verify && unsat.isEmpty then throw "report_to_dev: every specification is verified already"
  let tFinal := if verify then (unsat.back?.map (·.2)).getD zero else P.tFinal
  -- the error bound is for the state space: the output equation scales it by ‖C‖
  let errR2y := match P.C with
    | some C => LinearSys.Norm2Jacobi.step_norm2Float p C
    | none => one
  let some errs := LinearSys.linErrorBoundInitFloat (divUp error errR2y) tFinal
    | throw "wrong_value: the error bound must be positive and the horizon not negative"
  let Z := step_zerosFloat n 1
  let out : LinearSys.AdaptiveResult 𝕋 :=
    ⟨#[], #[], #[some ⟨step_mapCFloat P P.R0.c, step_mapRowsFloat P P.R0.G⟩], #[zero], #[zero],
      #[], #[], true⟩
  let s : LinearSys.AdaptiveRun 𝕋 := {
    unsat, tFinal, errR2y, taylor, save, errs := { errs with useApproxFun := false }
    startset := P.R0, Hstartp := P.R0, Pu := Z, Putotal := Z, Ginf := Z, Gzero := #[]
    Ghat := #[], girard := #[], t := zero, timeStep := tFinal, k := 0
    trials := ⟨#[], #[], #[], #[], #[], #[], #[]⟩, rcont := #[], rcontTp := #[], out }
  -- the share of the error for the reduction
  let (_, s) ← (step_reductionShareFloat p P).run s
  pure s

/-- The propagation matrices at the end of the step: `e^{A dt}`, and `e^{A t_{k+1}}` with an
input set (cached) or at the end of a verified stretch. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_propagationFloat (P : LinearSys.AdaptiveProblem 𝕋) (fc : Bool) (maxSpec : 𝕋) :
    RunM (LinearSys.Dense 𝕋 × Option (LinearSys.Dense 𝕋)) := do
  let s ← get
  let (t, dt) := (s.t, s.timeStep)
  let EAdt ← step_taylorFloat (LinearSys.TaylorLinSys.step_readEAdtFloat dt)
  if P.GU.c > 0 then
    let EAt ← step_taylorFloat (LinearSys.TaylorLinSys.step_readEAdtFloat t)
    let E := EAdt.step_matmulFloat EAt
    step_taylorFloat (LinearSys.TaylorLinSys.step_insertEAdtFloat (addUp t dt) E)
    return (EAdt, some E)
  if !fc && ltStrict (absolute (subUp dt maxSpec)) (step_litFloat 4835703278458517 82) then
    return (EAdt, some (← step_taylorFloat
      (LinearSys.TaylorLinSys.step_eAdtFloat P.expm (addUp t dt))))
  return (EAdt, none)

/-- The particular solution of the constant input over the step, saved for its step size, and
its sum propagated. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_constantInputFloat (P : LinearSys.AdaptiveProblem 𝕋) (idx : ℕ) (EAdt : LinearSys.Dense 𝕋) :
    RunM Unit := do
  if !step_isuFloat P then return
  if idx = 0 then throw "report_to_dev: the chosen step size is not saved"
  let Pu ← match ((← get).save.entries.getD (idx - 1) step_noEntryFloat).Pu with
    | some Pu => pure Pu
    | none => do
      let Pu ← step_particularConstantFloat P (← get).timeStep
      modify fun s => { s with save := { s.save with
        entries := s.save.entries.modify (idx - 1) fun e => { e with Pu := some Pu } } }
      pure Pu
  modify fun s => { s with Pu, Putotal := step_addFloat (EAdt.step_matmulFloat s.Putotal) Pu }

/-- The output sets of a step computed in full: the time-interval set (the enclosure, the boxes
of curvature and the input's solution) and the time-point set, mapped by `C`. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_fullSetsFloat (p : ℕ) (P : LinearSys.AdaptiveProblem 𝕋) (chosen : ℕ)
    (EAdt : LinearSys.Dense 𝕋) : RunM Unit := do
  let s ← get
  let Hstartp := step_plusFloat (step_linearMapFloat s.startset EAdt) s.Pu.d
  let enc := step_linCombFloat s.startset Hstartp
  let .errors Rc Rtp ← step_eventFloat p (.fullErrors s.k)
    | throw "report_to_dev: fullErrors gives the errors"
  -- the generators of the output sets: the enclosure's, the input set's, the boxes
  let s ← get
  let n := Hstartp.c.size
  let Z := step_zerosFloat n 1
  let pick := fun (a : Array (Option (LinearSys.Dense 𝕋))) => (a.getD chosen none).getD Z
  let T := s.trials
  let mut Gout := #[step_mapRowsFloat P enc.G]
  let mut Gtp := #[step_mapRowsFloat P Hstartp.G]
  let mut boxes := step_addFloat (pick T.boxFg) (pick T.GuG)
  if P.GU.c > 0 then
    boxes := step_addFloat (step_addFloat s.Ginf (pick T.boxFg)) (pick T.GuG)
    if !s.Gzero.isEmpty then
      let Gz := step_ofFnFloat s.Gzero.size n fun j i => (s.Gzero.getD j #[]).getD i zero
      Gout := Gout.push (step_mapRowsFloat P Gz)
      Gtp := Gtp.push (step_mapRowsFloat P Gz)
    Gtp := Gtp.push (step_mapRowsFloat P (step_diagFloat s.Ginf.d))
  Gout := Gout.push (step_mapRowsFloat P (step_diagFloat boxes.d))
  -- the sets mapped by C, the errors scaled
  let q := (step_mapCFloat P Hstartp.c).size
  let cat := fun (L : Array (LinearSys.Dense 𝕋)) => L.foldl step_vcatFloat ⟨0, q, #[]⟩
  let cOut := (step_addFloat (step_addFloat (step_colFloat enc.c) (pick T.boxFc)) (pick T.GuC)).d
  let out := { s.out with
    timeInterval := s.out.timeInterval.push (some ⟨step_mapCFloat P cOut, cat Gout⟩)
    timeIntervalError := s.out.timeIntervalError.push (mulUp s.errR2y Rc)
    timePoint := s.out.timePoint.push (some ⟨step_mapCFloat P Hstartp.c, cat Gtp⟩)
    timePointError := s.out.timePointError.push (mulUp s.errR2y Rtp) }
  set { s with Hstartp, rcont := s.rcont.push Rc, rcontTp := s.rcontTp.push Rtp, out }

/-- One step: its maximal step size, the trials, the propagation matrices, the chosen trial and
the reduction, the constant input's solution, the output sets, and the next start. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_stepFloat (p : ℕ) (P : LinearSys.AdaptiveProblem 𝕋) (first : Bool) : RunM Unit := do
  let nan : 𝕋 := divUp zero zero
  -- a. the maximal step size, and whether the step is computed in full
  let s ← get
  let (maxSpec, fc) := if s.unsat.isEmpty then (divUp one zero, true) else
    match LinearSys.VerifyTimeSwitch.step_switchFloat s.unsat s.t with
    | some r => r
    | none => (subUp s.tFinal s.t, false)
  let maxDt := step_min2Float (subUp s.tFinal s.t) maxSpec
  let startset := if fc then s.Hstartp else s.startset
  set { s with
    k := if first then 0 else s.k + 1, startset, timeStep := step_min2Float maxDt s.timeStep }
  -- b. trial step sizes until both errors are ok
  let (chosen, idxs) ← step_chooseFloat p P fc maxDt
  -- c. the propagation matrices at the end of the step
  let (EAdt, EAt1) ← step_propagationFloat P fc maxSpec
  -- d. the chosen trial: the particular solution of the input set propagated and reduced
  let s ← get
  let (k, dt) := (s.k, s.timeStep)
  let budget := if P.GU.c > 0 then step_atErrFloat s.errs.boundRed k chosen
    else zero
  let red ← if P.GU.c > 0 then
      match s.trials.PUzero.getD chosen none, s.trials.PUinf.getD chosen none with
      | some Gz, some Gi => step_reduceFloat p Gz Gi budget
      | _, _ => throw "report_to_dev: the chosen trial has no particular solution"
    else pure zero
  modify fun s =>
    { s with errs := { s.errs with stepRed := step_setListFloat s.errs.stepRed k zero red } }
  let _ ← step_eventFloat p (.accumulateErrors k chosen)
  let _ ← step_eventFloat p (.removeRedundantValues k chosen)
  -- e. the particular solution of the constant input
  step_constantInputFloat P (idxs.getD chosen 0) EAdt
  -- f. the output sets; a verified step has none and only restarts the time-point set
  if fc then step_fullSetsFloat p P chosen EAdt
  else
    let s ← get
    let Hstartp := if ltStrict (absolute (subUp dt maxSpec)) (step_litFloat 4835703278458517 82)
      then step_plusFloat (step_linearMapFloat P.R0 (EAt1.getD EAdt)) s.Putotal.d else s.Hstartp
    let out := { s.out with
      timeInterval := s.out.timeInterval.push none
      timeIntervalError := s.out.timeIntervalError.push nan
      timePoint := s.out.timePoint.push none, timePointError := s.out.timePointError.push nan }
    set { s with Hstartp, rcont := s.rcont.push nan, rcontTp := s.rcontTp.push nan, out }
  -- g. the next step starts where this one ends
  modify fun s =>
    let out := { s.out with
      time := s.out.time.push (addUp s.t dt), timeStep := s.out.timeStep.push dt
      budget := s.out.budget.push budget }
    { s with t := addUp s.t dt, errs := { s.errs with useApproxFun := true }, out }

/-- The steps until the horizon, at most `fuel`. -/
@[step_of LinearSys.reachAdaptiveTuningFloat]
def step_loopFloat (p : ℕ) (P : LinearSys.AdaptiveProblem 𝕋) : Bool → ℕ → RunM Unit
  | _, 0 => throw "report_to_dev: more steps than the loop allows"
  | first, fuel + 1 => do
    let s ← get
    if !ltStrict (step_litFloat 4835703278458517 82) (subUp s.tFinal s.t) then return
    step_stepFloat p P first
    step_loopFloat p P false fuel

end LinearSys.ReachAdaptiveTuning


-- =====================================  MAIN DEFINITION  ====================================== --

/-- CORA.cpp's `priv_reach_adaptive`: steps until the horizon, each with a step size that keeps
the errors in their bounds; the output sets once the errors respect them, with the cache and the
save data for the next run. -/
def LinearSys.reachAdaptiveTuningFloat (p : ℕ) (P : LinearSys.AdaptiveProblem 𝕋)
    (specTimes : List (List (𝕋 × 𝕋))) (error : 𝕋) (verify : Bool)
    (taylor : LinearSys.TaylorCache 𝕋) (save : LinearSys.AdaptiveSave 𝕋) :
    Except String (LinearSys.AdaptiveResult 𝕋 × LinearSys.TaylorCache 𝕋 ×
      LinearSys.AdaptiveSave 𝕋) := do
  -- 1. the run: the sets and the error bounds at the start
  let s ← LinearSys.ReachAdaptiveTuning.step_initFloat p P specTimes error verify taylor save
  -- 2. one step per pass until the horizon
  let (_, s) ← (LinearSys.ReachAdaptiveTuning.step_loopFloat p P true 1000000).run s
  -- 3. the output sets, once the errors respect their bounds
  match LinearSys.linErrorBoundFloat p s.errs (.checkErrors s.rcont.toList s.rcontTp.toList) with
  | some (_, .checks true ok) => pure ({ s.out with internalOk := ok }, s.taylor, s.save)
  | _ => throw "report_to_dev: the error bounds were not respected"

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
