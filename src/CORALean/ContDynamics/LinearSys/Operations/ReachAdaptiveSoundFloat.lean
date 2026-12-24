module

public import CORALean.ContDynamics.LinearSys.Definitions.AdaptiveSoundStep
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.BalanceScalesFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.NormUpperBoundFloat
public import CORALean.ContDynamics.LinearSys.Operations.VerifyZonoLevelFloat
public import CORALean.ContDynamics.LinearSys.Operations.VerifyZonoStepFloat
public import CORALean.ContSet.Interval.Float.Operations.MagnitudeMat
public import CORALean.Global.Float.HalfPow
public import CORALean.Global.Float.Sqrt
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `LinearSys.reachAdaptiveSoundFloat`, an adaptive reach that is an enclosure at every sound dtype

[1, Alg. 2] for `ẋ = Ax + Bu`, `y = Cx`, `x(0) ∈ ⟨c, G⟩`, `u(t) ∈ ⟨u_c, G_U⟩` over `[0, T]`, with
proved steps. Steps lie on `2^N` cells: level `i` has the size `T / 2^i`, a halving, which rounds
nothing, and its enclosures are computed once. A trial is `LinearSys.verifyZonoStepFloat` and its
error: too large, and it is halved; with room for twice it, the next step doubles where aligned.
The error is that of [1, Alg. 2] read off the set, per output, then its 2-norm: twice the spans of
the linear combination, twice the box of the curvature and rounding, the input's share of the step,
the input's later orders so far (within `emax / 2`) and the reduction's budget (`emax / 4`). It is
the paper's bound of the distance to the reachable outputs, not proved of the floats.

## Inputs
* `A` – float system matrix
* `c` – float center of the initial set
* `G` – float generators of the initial set
* `Bm` – float input matrix
* `uc` – float center of the input set
* `GU` – float generators of the input set
* `C` – float output matrix
* `cert` – Lyapunov certificate `(P, L, a, σ)` of `A`, if any
* `speed` – whether the curvature of a step is bounded from the speed `A x + u`
* `T` – horizon
* `emax` – bound on the error of every set
* `N` – finest level, `2^N` cells
* `skip` – stretches of cells `[a, b]` where no set is needed
* `fuel` – largest number of trials

## Output
* the steps in order, or none: a step of the finest level still exceeds `emax` or has no enclosure,
  the trials ran out, or the scales of `A` are not positive

## References

* [1] [M. Wetzlinger, N. Kochdumper, S. Bak and M. Althoff. "Fully-Automated Verification of Linear
      Systems Using Inner- and Outer-Approximations of Reachable Sets". IEEE Transactions on
      Automatic Control,
      2023.](../../../../../references/2023/wetzlinger-fully-automated-verification.md)
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m k p q : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- `|C| x`, rounded up: a box of radius `x` seen in the outputs. -/
@[step_of LinearSys.reachAdaptiveSoundFloat]
def LinearSys.step_adaptiveBoxOut (C : Mat 𝕋 q n) (x : Vec 𝕋 n) : Vec 𝕋 q :=
  fun i => sumUp fun l => mulUp (absolute (C i l)) (x l)

/-- A bound of `‖C‖₂`: the smaller of the Frobenius norm and `√(‖C‖₁ ‖C‖_∞)`. -/
@[step_of LinearSys.reachAdaptiveSoundFloat]
def LinearSys.step_adaptiveOutputNorm (C : Mat 𝕋 q n) : 𝕋 :=
  minimum (sqrtUp 30 (sumUp fun i => sumUp fun l => mulUp (C i l) (C i l)))
    (sqrtUp 30 (mulUp (maximumOver fun l => sumUp fun i => absolute (C i l))
      (maximumOver fun i => sumUp fun l => absolute (C i l))))

/-- The error the step adds for good: twice the later orders of the input, seen in the outputs. -/
@[step_of LinearSys.reachAdaptiveSoundFloat]
def LinearSys.step_adaptiveKeptError (C : Mat 𝕋 q n) (later : Vec 𝕋 n) : 𝕋 :=
  let v := LinearSys.step_adaptiveBoxOut C later
  normUp 30 fun i => addUp (v i) (v i)

/-- The error of the set at the end that is not kept: its rounding, twice the box past `b'`. -/
@[step_of LinearSys.reachAdaptiveSoundFloat]
def LinearSys.step_adaptiveStopError (C : Mat 𝕋 q n) (b : Vec 𝕋 n)
    (Z : LinearSys.VerifyZono 𝕋 n) : 𝕋 :=
  let v := LinearSys.step_adaptiveBoxOut C fun l => subUp (Z.r l) (b l)
  normUp 30 fun i => addUp (v i) (v i)

/-- The error of the set over the step that is not kept, from the set `Z` in the state space and
its image `Y`: twice the spans `C (g - g') / 2` of the linear combination, twice the box past `b'`
(curvature and rounding), and the input's share of the step. -/
@[step_of LinearSys.reachAdaptiveSoundFloat]
def LinearSys.step_adaptiveIntervalError (m : ℕ) (C : Mat 𝕋 q n) (b : Vec 𝕋 n)
    (share : List (Vec 𝕋 n) × Vec 𝕋 n) (Z : LinearSys.VerifyZono 𝕋 n)
    (Y : LinearSys.VerifyZono 𝕋 q) : 𝕋 :=
  let spans := (Y.G.drop m).take m
  let box := LinearSys.step_adaptiveBoxOut C fun l =>
    let x := subUp (Z.r l) (b l)
    addUp (addUp x x) (share.2 l)
  normUp 30 fun i =>
    let d := spans.foldl (fun acc g => addUp acc (absolute (g i))) zero
    addUp (addUp (addUp d d) (box i)) (share.1.foldl (fun acc g =>
      addUp acc (absolute (sumUp fun l => mulUp (C i l) (g l)))) zero)

/-- Whether the step over the cells `[j, j + w]` needs its sets: no skipped stretch holds it. -/
@[step_of LinearSys.reachAdaptiveSoundFloat]
def LinearSys.step_adaptiveFull (skip : List (ℕ × ℕ)) (j w : ℕ) : Bool :=
  !skip.any fun ab => decide (ab.1 ≤ j) && decide (j + w ≤ ab.2)

/-- A trial of the step `L` over the cells `[j, j + w]`, `share = (j + w) / 2^N`: the step, the
state and the kept error after it, and whether twice its error fits. None if the kept error exceeds
`share` of `emax / 2` or an error, with the reduction's bound `red share`, exceeds `emax`. -/
@[step_of LinearSys.reachAdaptiveSoundFloat]
def LinearSys.step_adaptiveTrial (s : Vec 𝕋 n) (C : Mat 𝕋 q n)
    (cert : Option (Krylov.LyapunovCertificateFloat 𝕋)) (emax red : 𝕋) (full : Bool) (j w : ℕ)
    (share budget : 𝕋) (L : LinearSys.VerifyZonoLevel 𝕋 n p) (st : LinearSys.VerifyZonoState 𝕋 n m)
    (kept : 𝕋) :
    Option (LinearSys.AdaptiveSoundStep 𝕋 q × LinearSys.VerifyZonoState 𝕋 n m × 𝕋 × Bool) :=
  match LinearSys.verifyZonoStepFloat s C cert full budget L st with
  | none => none
  | some r =>
  -- 1. the kept error, within its share of the horizon
  let kept' := addUp kept (LinearSys.step_adaptiveKeptError C r.share.2)
  let reduced := mulUp red share
  if !le kept' (mulUp (half emax) share) then none else
  -- 2. the error of the set at the end of the step
  let ep := addUp (addUp (LinearSys.step_adaptiveStopError C r.state.b r.stop) kept') reduced
  if !le ep emax then none else
  match r.sets with
  | none => some (⟨j, w, L.Δt, budget, ep, ep, none⟩, r.state, kept', true)
  | some (Z, Y, Ye) =>
  -- 3. the error of the set over the step
  let e := LinearSys.step_adaptiveIntervalError m C r.state.b r.share Z Y
  let ei := addUp (addUp e kept) reduced
  if !le ei emax then none else
  some (⟨j, w, L.Δt, budget, ei, ep, some (Y, Ye)⟩, r.state, kept', le (addUp ei e) emax)

/-- The trials from the cell `j` at the level `i`, at most `fuel` of them, the steps so far in
`out` (latest first): a trial that fails is halved, a step with room for twice its error is followed
by one of twice its size where that starts at a multiple of itself. -/
@[step_of LinearSys.reachAdaptiveSoundFloat]
def LinearSys.step_adaptiveTrials (s : Vec 𝕋 n) (C : Mat 𝕋 q n)
    (cert : Option (Krylov.LyapunovCertificateFloat 𝕋)) (emax red bmax : 𝕋) (N : ℕ)
    (skip : List (ℕ × ℕ)) (level : ℕ → Option (LinearSys.VerifyZonoLevel 𝕋 n p)) :
    ℕ → ℕ → ℕ → 𝕋 → LinearSys.VerifyZonoState 𝕋 n m → 𝕋 → List (LinearSys.AdaptiveSoundStep 𝕋 q) →
      Option (List (LinearSys.AdaptiveSoundStep 𝕋 q))
  | 0, j, _, _, _, _, out => if 2 ^ N ≤ j then some out.reverse else none
  | fuel + 1, j, i, share, st, kept, out =>
    if 2 ^ N ≤ j then some out.reverse else
    let w := 2 ^ (N - i)                                                 -- the cells of level i
    let share' := addUp share (halfPow i one)                            -- (j + w) / 2^N
    match (level i).bind fun L =>
        LinearSys.step_adaptiveTrial s C cert emax red (LinearSys.step_adaptiveFull skip j w) j w
          share' (halfPow i bmax) L st kept
      with
    | some (r, st', kept', room) =>
      let i' := if room && decide (0 < i) && decide ((j + w) % (2 * w) = 0) then i - 1 else i
      LinearSys.step_adaptiveTrials s C cert emax red bmax N skip level fuel (j + w) i' share' st'
        kept' (r :: out)
    | none => if i < N then
        LinearSys.step_adaptiveTrials s C cert emax red bmax N skip level fuel j (i + 1) share st
          kept out
      else none


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The steps over `[0, T]`, each with its output sets over the step and at its end and with errors
within `emax`: the scales, the input's boxes, one table of levels, then the trials. -/
def LinearSys.reachAdaptiveSoundFloat (A : Mat 𝕋 n n) (c : Vec 𝕋 n) (G : Mat 𝕋 n m)
    (Bm : Mat 𝕋 n k) (uc : Vec 𝕋 k) (GU : Mat 𝕋 k p) (C : Mat 𝕋 q n)
    (cert : Option (Mat 𝕋 n n × Mat 𝕋 n n × 𝕋 × 𝕋)) (speed : Bool) (T emax : 𝕋) (N : ℕ)
    (skip : List (ℕ × ℕ)) (fuel : ℕ) : Option (List (LinearSys.AdaptiveSoundStep 𝕋 q)) :=
  -- 1. the scales, the weight, the input's boxes `[B u_c]` and `[B G_U]`
  let s := (MatExp.balanceScalesFloat A).sup
  let wt := cert.map fun (P, L, a, σ) => Krylov.lyapunovCertificateFloat A P L a σ
  let u₀ : Interval (Mat 𝕋 n 1) :=
    (⟨matMulDown Bm fun j _ => uc j, matMulUp Bm fun j _ => uc j⟩ : Interval _).materialiseMat
  let MU : Interval (Mat 𝕋 n p) := (⟨matMulDown Bm GU, matMulUp Bm GU⟩ : Interval _).materialiseMat
  if !(List.finRange n).all fun i => ltStrict zero (s i) then none else
  -- 2. the bound of the reduction at the horizon, zero without a varying input
  let varies := !(List.finRange n).all fun l => (List.finRange p).all fun j =>
    le (MU.magnitudeMat l j) zero
  let red := if varies then half (half emax) else zero
  let bmax := divUp red (LinearSys.step_adaptiveOutputNorm C)            -- in the state space
  -- 3. the levels, each computed when it is first read
  let table := (Array.range (N + 1)).map fun i =>
    Thunk.mk fun _ => LinearSys.verifyZonoLevelFloat A s u₀ MU (halfPow i T) true speed
  let level := fun i => (table[i]?).bind Thunk.get
  -- 4. the first trial's level: the coarsest with `‖A‖_∞ Δt ≤ 1`, a guess that the trials correct
  let ν := mulUp (MatExp.normUpperBound (Interval.point A)) T
  let i₀ := ((List.range N).find? fun i => le (halfPow i ν) one).getD N
  -- 5. the trials from there, `⟨c, G⟩` and `Φ = I` at `t = 0`
  LinearSys.step_adaptiveTrials s C wt emax red bmax N skip level fuel 0 i₀ zero
    ⟨c, G, zero, fun i j => if i = j then one else zero, zero, [], fun _ => zero, zero, zero,
      zero⟩ zero []

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
