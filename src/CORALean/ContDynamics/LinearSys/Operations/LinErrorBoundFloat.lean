module

public import CORALean.ContDynamics.LinearSys.Definitions.LinErrorBound
public import CORALean.Global.Float.FloatOps
public import CORALean.Global.Float.RatUp
public import CORALean.Global.Float.Sqrt

@[expose] public section

/-!
# The methods of CORA's `linErrorBound`, in CORA.cpp's order

The bookkeeping of CORA's tuning of [1, Alg. 2] as CORA.cpp's `LinErrorBound`
(`priv_lin_error_bound.cpp`) computes it: every operation in its order, MATLAB's `min` and `max`
skipping NaN, the literals as the doubles they are.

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

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]

namespace LinearSys.LinErrorBound


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- Entry `[k][i]`, zero if missing. -/
@[step_of LinearSys.linErrorBoundFloat]
def step_atFloat (l : List (List 𝕋)) (k i : ℕ) : 𝕋 := (l.getD k []).getD i zero

/-- `l` with entry `k` set to `v`, grown by `d` as MATLAB grows an array. -/
@[step_of LinearSys.linErrorBoundFloat]
def step_setFloat {α : Type} (l : List α) (k : ℕ) (d v : α) : List α :=
  (l ++ List.replicate (k + 1 - l.length) d).set k v

/-- `l` with entry `[k][i]` set to `v`, grown by `d`. -/
@[step_of LinearSys.linErrorBoundFloat]
def step_putFloat {α : Type} (l : List (List α)) (k i : ℕ) (d v : α) : List (List α) :=
  step_setFloat l k [] (step_setFloat (l.getD k []) i d v)

/-- `std::min(a, b)`: `b < a ? b : a`. -/
@[step_of LinearSys.linErrorBoundFloat]
def step_min2Float (a b : 𝕋) : 𝕋 := if ltStrict b a then b else a

/-- `std::max(a, b)`: `a < b ? b : a`. -/
@[step_of LinearSys.linErrorBoundFloat]
def step_max2Float (a b : 𝕋) : 𝕋 := if ltStrict a b then b else a

/-- NaN. -/
@[step_of LinearSys.linErrorBoundFloat]
def step_nanFloat : 𝕋 := divUp zero zero

/-- Infinity. -/
@[step_of LinearSys.linErrorBoundFloat]
def step_infFloat : 𝕋 := divUp one zero

/-- The smallest value that is not NaN (MATLAB's `min`), NaN if there is none. -/
@[step_of LinearSys.linErrorBoundFloat]
def step_minNaNFloat (xs : List 𝕋) : 𝕋 :=
  let r := xs.foldl (fun (m, any) v =>
    if ToRat.isNaN v then (m, any) else (if any then step_min2Float m v else v, true))
    (step_infFloat, false)
  if r.2 then r.1 else step_nanFloat

/-- The largest value that is not NaN (MATLAB's `max`), NaN if there is none. -/
@[step_of LinearSys.linErrorBoundFloat]
def step_maxNaNFloat (xs : List 𝕋) : 𝕋 :=
  let r := xs.foldl (fun (m, any) v =>
    if ToRat.isNaN v then (m, any) else (if any then step_max2Float m v else v, true))
    (neg step_infFloat, false)
  if r.2 then r.1 else step_nanFloat

/-- The double `m 2^-e`, exactly. -/
@[step_of LinearSys.linErrorBoundFloat]
def step_litFloat (m e : ℕ) : 𝕋 := ratUp ((m : ℚ) / 2 ^ e)

/-- The machine epsilon `2^-52`. -/
@[step_of LinearSys.linErrorBoundFloat]
def step_epsFloat : 𝕋 := step_litFloat 1 52

/-- The condition number (2-norm) of `[a b; c d]` from its singular values. -/
@[step_of LinearSys.linErrorBoundFloat]
def step_cond2x2Float (p : ℕ) (a b c d : 𝕋) : 𝕋 :=
  let frob2 := addUp (addUp (addUp (mulUp a a) (mulUp b b)) (mulUp c c)) (mulUp d d)
  let det := absolute (subUp (mulUp a d) (mulUp b c))
  let plus := sqrtUp p (step_max2Float (addUp frob2 (mulUp (addUp one one) det)) zero)
  let minus := sqrtUp p (step_max2Float (subUp frob2 (mulUp (addUp one one) det)) zero)
  divUp (addUp plus minus) (subUp plus minus)

/-- `[a b; c d] x = r` by LU with partial pivoting, as MATLAB's backslash. -/
@[step_of LinearSys.linErrorBoundFloat]
def step_solve2x2Float (a b c d r1 r2 : 𝕋) : 𝕋 × 𝕋 :=
  let (a, b, c, d, r1, r2) :=
    if ltStrict (absolute a) (absolute c) then (c, d, a, b, r2, r1) else (a, b, c, d, r1, r2)
  let l := divUp c a
  let u22 := subUp d (mulUp l b)
  let y2 := subUp r2 (mulUp l r1)
  let x2 := divUp y2 u22
  (divUp (subUp r1 (mulUp b x2)) a, x2)

/-- Whether some entry is below `limit`. -/
@[step_of LinearSys.linErrorBoundFloat]
def step_anyBelowFloat (v : List 𝕋) (limit : 𝕋) : Bool := v.any fun x => ltStrict x limit

/-- Whether some entry is above `limit`. -/
@[step_of LinearSys.linErrorBoundFloat]
def step_anyAboveFloat (v : List 𝕋) (limit : 𝕋) : Bool := v.any fun x => ltStrict limit x


/-- `nextBounds`: the bounds of trial `kIter` of step `k` at the step size `Δt` from `t`. -/
@[step_of LinearSys.linErrorBoundFloat]
def step_nextBoundsFloat (b : LinErrorBound 𝕋) (Δt t : 𝕋) (k kIter : ℕ) :
    LinErrorBound 𝕋 :=
  let timeSteps := step_putFloat b.timeSteps k kIter zero Δt
  let prevAcc := b.cumAcc.getD (k - 1) zero
  let remacc := if k = 0 then subUp b.emax b.boundRedMax
    else subUp (subUp b.emax b.boundRedMax) prevAcc
  let boundRemacc := step_setFloat b.boundRemacc k zero remacc
  let accShare := divUp (mulUp remacc Δt) (subUp b.tFinal t)
  let boundAcc := step_putFloat b.boundAcc k kIter zero accShare
  let redTk := divUp (mulUp b.boundRedMax (addUp t Δt)) b.tFinal
  let (red, rem) := if k = 0 then (redTk, subUp b.emax redTk)
    else (subUp redTk (b.cumRed.getD (k - 1) zero), subUp (subUp b.emax redTk) prevAcc)
  { b with
    timeSteps, boundRemacc, boundAcc, boundRed := step_putFloat b.boundRed k kIter zero red
    boundRem := step_putFloat b.boundRem k kIter zero rem }

/-- `accumulateErrors`: the running sums with the chosen trial of step `k`. -/
@[step_of LinearSys.linErrorBoundFloat]
def step_accumulateErrorsFloat (b : LinErrorBound 𝕋) (k kIter : ℕ) : LinErrorBound 𝕋 :=
  let acc := step_atFloat b.stepAcc k kIter
  let red := b.stepRed.getD k zero
  if k = 0 then { b with cumAcc := [acc], cumRed := [red] } else
  { b with
    cumAcc := b.cumAcc ++ [addUp (b.cumAcc.getLastD zero) acc]
    cumRed := b.cumRed ++ [addUp (b.cumRed.getLastD zero) red] }

/-- `removeRedundantValues`: step `k` keeps its chosen trial only. -/
@[step_of LinearSys.linErrorBoundFloat]
def step_removeRedundantValuesFloat (b : LinErrorBound 𝕋) (k kIter : ℕ) :
    LinErrorBound 𝕋 :=
  let keep := fun l : List (List 𝕋) => step_setFloat l k [] [step_atFloat l k kIter]
  { b with
    seqNonacc := keep b.seqNonacc, idvPUtkplus1 := keep b.idvPUtkplus1
    idvF := keep b.idvF, idvG := keep b.idvG, idvLinComb := keep b.idvLinComb
    idvPUtauk := keep b.idvPUtauk, stepAcc := keep b.stepAcc, boundRem := keep b.boundRem
    boundAcc := keep b.boundAcc, boundRed := keep b.boundRed, timeSteps := keep b.timeSteps }

/-- `fullErrors`: the errors of the time-interval and the time-point set of step `k`. -/
@[step_of LinearSys.linErrorBoundFloat]
def step_fullErrorsFloat (b : LinErrorBound 𝕋) (k : ℕ) : 𝕋 × 𝕋 :=
  let nonacc := step_atFloat b.seqNonacc k 0
  let red := b.cumRed.getD k zero
  let cont := if k = 0 then addUp nonacc red
    else addUp (addUp nonacc (b.cumAcc.getD (k - 1) zero)) red
  (cont, addUp (b.cumAcc.getD k zero) red)

/-- `checkErrors`: whether the committed errors respect their bounds, and whether the
bookkeeping is consistent (the recomputed full errors agree up to `10⁻⁹`). -/
@[step_of LinearSys.linErrorBoundFloat]
def step_checkErrorsFloat (b : LinErrorBound 𝕋) (RoutError RoutTpError : List 𝕋) :
    Bool × Bool :=
  -- the values of the chosen trial of every step
  let K := b.timeSteps.length
  let ks := List.range K
  let first := fun l : List (List 𝕋) => ks.map fun k => step_atFloat l k 0
  let tVec := first b.timeSteps
  let nonacc := first b.seqNonacc
  let acc := first b.stepAcc
  let nonaccBound := first b.boundRem
  let accBound := first b.boundAcc
  let redBound := first b.boundRed
  let full := fun k => !ToRat.isNaN (nonacc.getD k zero)
  -- the time-point errors (zero without), and the totals the values are checked against
  let tp := if RoutTpError.isEmpty then List.replicate K zero else RoutTpError
  let cumAcc := fun k => b.cumAcc.getD k zero
  let cumRed := fun k => b.cumRed.getD k zero
  let accTotalBound := ks.map fun k =>
    subUp (addUp (cumAcc k) (accBound.getD k zero)) (acc.getD k zero)
  let totalError := fun k =>
    addUp (subUp (addUp (nonacc.getD k zero) (cumAcc k)) (acc.getD k zero)) (cumRed k)
  let totalErrorTp := fun k => addUp (cumAcc k) (cumRed k)
  -- the signs, and the full errors below emax
  let fullKs := ks.filter full
  let fullErr := fullKs.map fun k => RoutError.getD k zero
  let fullTp := fullKs.map fun k => tp.getD k zero
  let fullNonacc := fullKs.map fun k => nonacc.getD k zero
  let negative := [fullErr, fullTp, fullNonacc, acc, b.stepRed, nonaccBound, accBound, redBound,
    accTotalBound].any fun v => step_anyBelowFloat v zero
  let res1 := !negative && !(step_anyAboveFloat fullErr b.emax || step_anyAboveFloat fullTp b.emax)
  -- the recomputed full errors
  let anyTp := tp.any fun v => !(le v zero && le zero v)
  let agree := step_litFloat 4835703278458517 82
  let recomputed := fullKs.all fun k =>
    !ltStrict agree (absolute (subUp (totalError k) (RoutError.getD k zero))) &&
    !(anyTp && ltStrict agree (absolute (subUp (totalErrorTp k) (tp.getD k zero))))
  -- the accumulating errors and their linearly increasing bound
  let res2 := !step_anyAboveFloat nonacc b.emax &&
    !(step_anyAboveFloat b.cumAcc b.emax ||
      step_anyAboveFloat b.cumAcc (subUp b.emax b.boundRedMax))
  let below := ks.all fun k => !ltStrict (nonaccBound.getD k zero) (nonacc.getD k zero)
  let accOk := ks.all fun k =>
    !(ltStrict (cumAcc k) (acc.getD k zero) || ltStrict (accBound.getD k zero) (acc.getD k zero))
  let finalValue := subUp b.emax b.boundRedMax
  let cumsumT := (tVec.foldl (fun (s, l) x => (addUp s x, l ++ [addUp s x])) (zero, [])).2
  let lastT := cumsumT.getD (K - 1) zero
  let tol := neg (mulUp (nsmulUp 10 one) step_epsFloat)
  let linOk := ks.all fun k =>
    let linBound := divUp (mulUp finalValue (cumsumT.getD k zero)) lastT
    !(ltStrict linBound (cumAcc k) || ltStrict (subUp linBound (accTotalBound.getD k zero)) tol)
  -- the reduction errors
  let res3 := !step_anyAboveFloat b.cumRed b.emax
  let redOk := ks.all fun k =>
    let s := b.stepRed.getD k zero
    !(ltStrict (cumRed k) s || ltStrict (redBound.getD k zero) s ||
      ltStrict b.boundRedMax (cumRed k))
  (res1 && res2 && res3, recomputed && below && accOk && linOk && redOk)

/-- The errors of the auxiliary sets `V_i = e^{A i Δt} Δt GU`, `i = 0, …, 99`, given `e^{A Δt}`
(`eAdt`), `Δt = tFinal/100`: the 2-norms of the row sums of `|V_i|`. -/
@[step_of LinearSys.linErrorBoundFloat]
def step_auxiliaryErrorsFloat (p : ℕ) {n m : ℕ} (eAdt : Mat 𝕋 n n) (GU : Mat 𝕋 n m)
    (Δt : 𝕋) :
    List 𝕋 :=
  let DtU : Mat 𝕋 n m := fun i j => mulUp (GU i j) Δt
  let I : Mat 𝕋 n n := fun i j => if i = j then one else zero
  let rowNorm := fun V : Mat 𝕋 n m =>
    sqrtUp p ((List.finRange n).foldl (fun s i =>
      let r := sumUp fun j => absolute (V i j)
      addUp s (mulUp r r)) zero)
  -- `e^{A i Δt}` carried as stored rows, so that a read does not replay the earlier products
  let view := fun R : Vector (Vector 𝕋 n) n => (fun i j => R[i][j] : Mat 𝕋 n n)
  let store := fun M : Mat 𝕋 n n => Vector.ofFn fun i => Vector.ofFn fun j => M i j
  ((List.range 100).foldl (fun (R, errs) _ =>
    (store (matMulUp (view R) eAdt), errs ++ [rowNorm (matMulUp (view R) DtU)]))
    (store I, ([] : List 𝕋))).2

/-- The index of the mesh of shares of `emax` for the reduction error that leaves the smallest
final order. -/
@[step_of LinearSys.linErrorBoundFloat]
def step_bestMeshIndexFloat (cumsum : List 𝕋) (emax : 𝕋) : ℤ :=
  let cs := cumsum.toArray
  let d := divUp one (nsmulUp 999 one)
  let r := (List.range 999).foldl (fun (best, minIdx) i0 =>
    let pct := mulUp (nsmulUp i0 one) d
    let lim := mulUp emax pct
    let idx := ((List.range 100).reverse.find? fun j0 => ltStrict (cs.getD j0 zero) lim).map
      (· + 1) |>.getD 0
    let N := divUp one (subUp one pct)
    let finalOrder := mulUp N (nsmulUp (101 - idx) one)
    if ltStrict finalOrder best then (finalOrder, (idx : ℤ)) else (best, minIdx))
    (nsmulUp 101 one, (1 : ℤ))
  r.2

/-- `computeErrorBoundReduction`: the reduction error at the horizon, from `e^{A tFinal/100}`
(`eAdt`) and the generators `GU` of the input set. -/
@[step_of LinearSys.linErrorBoundFloat]
def step_computeErrorBoundReductionFloat (p : ℕ) {n m : ℕ} (b : LinErrorBound 𝕋)
    (eAdt : Mat 𝕋 n n) (GU : Mat 𝕋 n m) : LinErrorBound 𝕋 :=
  let total := sumUp fun i => sumUp fun j => absolute (GU i j)
  if le total zero && le zero total then { b with boundRedMax := zero } else
  let errV := step_auxiliaryErrorsFloat p eAdt GU (divUp b.tFinal (nsmulUp 100 one))
  let sum := errV.foldl addUp zero
  -- a stable sort by the share of the total error
  let keyed := (List.range 100).map fun i => (divUp (errV.getD i zero) sum, i)
  let sorted := keyed.foldl (fun acc x =>
    let (lo, hi) := acc.span fun y => !ltStrict x.1 y.1
    lo ++ x :: hi) []
  let cumsum := (sorted.foldl (fun (s, l) (_, i) =>
    let s' := addUp s (errV.getD i zero); (s', l ++ [s'])) (zero, ([] : List 𝕋))).2
  let minIdx := step_bestMeshIndexFloat cumsum b.emax
  let factor := if minIdx ≥ 1 then nsmulUp (minIdx - 1).toNat one else neg one
  { b with boundRedMax := mulUp b.emax (mulUp factor (divUp one (nsmulUp 999 one))) }

/-- `updateCoefficientsApproxFun`: the coefficients of the approximation functions through the
trials; `none` if the fit is ill-conditioned (CORA's error). -/
@[step_of LinearSys.linErrorBoundFloat]
def step_updateCoefficientsApproxFunFloat (p : ℕ) (b : LinErrorBound 𝕋) (k kIter : ℕ)
    (fullcomp : Bool) : Option (LinErrorBound 𝕋) :=
  if !b.useApproxFun then some b else
  -- the linear coefficients from the trial alone
  let dt := step_atFloat b.timeSteps k kIter
  let dt2 := mulUp dt dt
  let b := if fullcomp then
      { b with
        coeffLinCombB := divUp (step_atFloat b.idvLinComb k kIter) dt
        coeffPUtaukB := divUp (step_atFloat b.idvPUtauk k kIter) dt }
    else b
  if kIter = 0 then
    -- the first trial: the quadratic coefficients with `b = 0`
    let b := if fullcomp then
        { b with
          coeffF := (divUp (step_atFloat b.idvF k kIter) dt2, zero)
          coeffG := (divUp (step_atFloat b.idvG k kIter) dt2, zero) }
      else b
    some { b with coeffPUtkplus1 := (divUp (step_atFloat b.idvPUtkplus1 k kIter) dt2, zero) }
  else
  -- later trials: `a Δt² + b Δt` through the last two, unless the fit is ill-conditioned
  let dtPrev := step_atFloat b.timeSteps k (kIter - 1)
  let m11 := mulUp dtPrev dtPrev
  let m21 := mulUp dt dt
  let cond := step_cond2x2Float p m11 dtPrev m21 dt
  if ltStrict (absolute (divUp one cond)) step_epsFloat then none else
  let fit := fun l : List (List 𝕋) =>
    step_solve2x2Float m11 dtPrev m21 dt (step_atFloat l k (kIter - 1))
    (step_atFloat l k kIter)
  let b := { b with coeffPUtkplus1 := fit b.idvPUtkplus1 }
  if !fullcomp then some b else
  let cF := fit b.idvF
  let cF := if ltStrict cF.2 zero then (divUp (step_atFloat b.idvF k kIter) dt2, zero) else cF
  some { b with coeffF := cF, coeffG := fit b.idvG }

/-- `updateBisection`: the brackets of the step size with trial `kIter` of step `k`. -/
@[step_of LinearSys.linErrorBoundFloat]
def step_updateBisectionFloat (b : LinErrorBound 𝕋) (k kIter : ℕ) (isU : Bool) (Δt : 𝕋) :
    LinErrorBound 𝕋 :=
  let accOk := (b.boundAccOk.getD k []).getD kIter false
  let nonaccOk := (b.boundNonaccOk.getD k []).getD kIter false
  let accPerc := divUp (step_atFloat b.stepAcc k kIter) (step_atFloat b.boundAcc k kIter)
  let nonaccPerc := divUp (step_atFloat b.seqNonacc k kIter) (step_atFloat b.boundRem k kIter)
  let accNow : Bracket 𝕋 := ⟨Δt, step_atFloat b.idvPUtkplus1 k kIter, accPerc, accOk⟩
  let nonaccNow : Bracket 𝕋 :=
    ⟨Δt, step_atFloat b.seqNonacc k kIter, nonaccPerc, nonaccOk⟩
  if kIter = 0 then
    { b with
      lbAcc := ⟨zero, zero, zero, true⟩, lbNonacc := ⟨zero, zero, zero, true⟩
      ubAcc := accNow, ubNonacc := nonaccNow }
  else
  -- a step that fails, or exceeds the bracket, is the new upper end, any other the lower one
  let update := fun (lb ub now : Bracket 𝕋) =>
    if !now.ok || ltStrict ub.timeStep Δt then
      ((if ltStrict ub.timeStep Δt then ub else lb), now) else (now, ub)
  let (lbAcc, ubAcc) := if isU then update b.lbAcc b.ubAcc accNow else (b.lbAcc, b.ubAcc)
  let (lbNonacc, ubNonacc) := update b.lbNonacc b.ubNonacc nonaccNow
  { b with lbAcc, ubAcc, lbNonacc, ubNonacc }

/-- The step size at which all errors meet the remaining error of the step. -/
@[step_of LinearSys.linErrorBoundFloat]
def step_remainingErrorStepFloat (p : ℕ) (b : LinErrorBound 𝕋) (k kIter : ℕ) (sf : 𝕋) :
    𝕋 :=
  let a := addUp (addUp b.coeffPUtkplus1.1 b.coeffF.1) b.coeffG.1
  let bb := addUp (addUp (addUp (addUp b.coeffPUtkplus1.2 b.coeffF.2) b.coeffG.2)
    b.coeffLinCombB) b.coeffPUtaukB
  let c := neg (step_atFloat b.boundRem k kIter)
  let four := nsmulUp 4 one
  let root := sqrtUp p (subUp (mulUp bb bb) (mulUp (mulUp four a) c))
  let inv := divUp one (mulUp (addUp one one) a)
  mulUp sf (step_maxNaNFloat [mulUp inv (addUp (neg bb) root), mulUp inv (subUp (neg bb) root)])

/-- The proposal of the approximation functions. -/
@[step_of LinearSys.linErrorBoundFloat]
def step_approxFunFloat (p : ℕ) (b : LinErrorBound 𝕋) (t : 𝕋) (k kIter : ℕ)
    (fullcomp : Bool) (Δt maxΔt : 𝕋) : 𝕋 :=
  let thousand := nsmulUp 1000 one
  let nonaccShare := divUp (step_atFloat b.seqNonacc k kIter) (step_atFloat b.boundRem k kIter)
  let accShare := divUp (step_atFloat b.stepAcc k kIter) (step_atFloat b.boundAcc k kIter)
  if k = 0 && (ltStrict thousand nonaccShare || ltStrict thousand accShare) then
    mulUp (step_litFloat 5764607523034235 59) Δt else
  let sf := step_litFloat 8106479329266893 53
  let predLin := mulUp sf (mulUp (divUp one b.coeffPUtkplus1.1)
    (subUp (divUp (b.boundRemacc.getD k zero) (subUp b.tFinal t)) b.coeffPUtkplus1.2))
  let predRem := if fullcomp then step_remainingErrorStepFloat p b k kIter sf else step_infFloat
  step_minNaNFloat [maxΔt, predLin, predRem]

/-- The proposal of the bisection. -/
@[step_of LinearSys.linErrorBoundFloat]
def step_bisectionFloat (p : ℕ) (b : LinErrorBound 𝕋) (t : 𝕋) (k : ℕ) (fullcomp : Bool)
    (maxΔt : 𝕋) (isU : Bool) : 𝕋 :=
  let eaccTotal := if k = 0 then zero else b.cumAcc.getD (k - 1) zero
  let p95 := step_litFloat 4278419646001971 52
  let half := half one
  -- the accumulating error: extrapolation up to the linear bound, or bisection
  let (predAcc, slopeAcc) : 𝕋 × 𝕋 :=
    if !isU then (step_infFloat, zero) else
    if b.ubAcc.ok then
      let boundSlope := divUp (subUp b.emax b.boundRedMax) b.tFinal
      let slope := divUp (subUp b.ubAcc.err b.lbAcc.err) (subUp b.ubAcc.timeStep b.lbAcc.timeStep)
      if ltStrict slope boundSlope then (step_infFloat, slope) else
      let add := divUp (subUp (subUp (mulUp boundSlope (addUp t b.lbAcc.timeStep)) eaccTotal)
        b.lbAcc.err) (subUp slope boundSlope)
      (addUp b.lbAcc.timeStep add, slope)
    else
      let factor := if k = 0 then half else
        sqrtUp p (divUp (subUp p95 b.lbAcc.perc) (subUp b.ubAcc.perc b.lbAcc.perc))
      (addUp b.lbAcc.timeStep (mulUp factor (subUp b.ubAcc.timeStep b.lbAcc.timeStep)), zero)
  -- the non-accumulating error
  let predNonacc : 𝕋 := if !fullcomp then step_infFloat else
    let pred := if b.ubNonacc.ok then
        let slope := divUp (subUp b.ubNonacc.err b.lbNonacc.err)
          (subUp b.ubNonacc.timeStep b.lbNonacc.timeStep)
        let add := if isU then
          divUp (subUp (subUp (subUp (subUp b.emax (divUp (mulUp b.boundRedMax t) b.tFinal))
            eaccTotal) b.lbAcc.err) b.lbNonacc.err)
            (subUp (addUp slopeAcc slope) (divUp b.boundRedMax b.tFinal))
          else divUp (subUp b.emax b.lbNonacc.err) slope
        addUp b.lbNonacc.timeStep add
      else
        let factor := if k = 0 then half else
          divUp (subUp p95 b.lbNonacc.perc) (subUp b.ubNonacc.perc b.lbNonacc.perc)
        addUp b.lbNonacc.timeStep (mulUp factor (subUp b.ubNonacc.timeStep b.lbNonacc.timeStep))
    if ltStrict pred zero then step_infFloat else pred
  step_minNaNFloat [predNonacc, predAcc, maxΔt]

/-- Whether the proposal of the approximation functions is refused. -/
@[step_of LinearSys.linErrorBoundFloat]
def step_proposalRefusedFloat (b : LinErrorBound 𝕋) (Δt : 𝕋) : Bool :=
  [(b.lbAcc, b.ubAcc), (b.lbNonacc, b.ubNonacc)].any fun (lb, ub) =>
    le Δt lb.timeStep || (le ub.timeStep Δt && !ub.ok) || (le Δt ub.timeStep && ub.ok)

/-- `estimateTimeStepSize`: the next trial step size, and the object (whose `useApproxFun` is
dropped if the approximation functions' proposal is refused). -/
@[step_of LinearSys.linErrorBoundFloat]
def step_estimateTimeStepSizeFloat (p : ℕ) (b : LinErrorBound 𝕋) (t : 𝕋) (k kIter : ℕ)
    (fullcomp : Bool) (Δt maxΔt : 𝕋) (isU : Bool) : 𝕋 × LinErrorBound 𝕋 :=
  let (Δt, b) := if b.useApproxFun then
      let Δt := step_approxFunFloat p b t k kIter fullcomp Δt maxΔt
      (Δt, { b with useApproxFun := !step_proposalRefusedFloat b Δt })
    else (Δt, b)
  if b.useApproxFun then (Δt, b) else (step_bisectionFloat p b t k fullcomp maxΔt isU, b)

end LinearSys.LinErrorBound


-- =====================================  MAIN DEFINITION  ====================================== --

open LinearSys.LinErrorBound in
/-- One call of a method of CORA's `linErrorBound` on `b`: the object after it and what the method
returns; `none` where CORA raises an error (an ill-conditioned fit of the approximation
functions). `p` is the number of Newton steps of a square root, unused at `nearest`. -/
def LinearSys.linErrorBoundFloat (p : ℕ) (b : LinearSys.LinErrorBound 𝕋)
    (e : LinearSys.LinErrorBound.Event 𝕋) :
    Option (LinearSys.LinErrorBound 𝕋 × LinearSys.LinErrorBound.Output 𝕋) :=
  match e with
  | .nextBounds Δt t k kIter => some (b.step_nextBoundsFloat Δt t k kIter, .none)
  | .accumulateErrors k kIter => some (b.step_accumulateErrorsFloat k kIter, .none)
  | .removeRedundantValues k kIter => some (b.step_removeRedundantValuesFloat k kIter, .none)
  | .fullErrors k => let (c, tp) := b.step_fullErrorsFloat k; some (b, .errors c tp)
  | .checkErrors R Rtp => let (res, ok) := b.step_checkErrorsFloat R Rtp; some (b, .checks res ok)
  | .computeErrorBoundReduction eAdt GU =>
    some (step_computeErrorBoundReductionFloat p b eAdt GU, .none)
  | .updateCoefficientsApproxFun k kIter fullcomp =>
    (step_updateCoefficientsApproxFunFloat p b k kIter fullcomp).map (·, .none)
  | .updateBisection k kIter isU Δt => some (b.step_updateBisectionFloat k kIter isU Δt, .none)
  | .estimateTimeStepSize t k kIter fullcomp Δt maxΔt isU =>
    let (Δt', b') := step_estimateTimeStepSizeFloat p b t k kIter fullcomp Δt maxΔt isU
    some (b', .timeStep Δt')

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
