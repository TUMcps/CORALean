module

public import CORALean.ContDynamics.LinearSys.Definitions.VerifySupportPassTrace
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.ExpBallFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.VerifyCorrectionInputFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.VerifyCorrectionStateFloat
public import CORALean.ContDynamics.LinearSys.Operations.VerifyBoxDotDownFloat
public import CORALean.ContDynamics.LinearSys.Operations.VerifyBoxDotUpFloat
public import CORALean.ContDynamics.LinearSys.Operations.VerifyInputInnerFloat
public import CORALean.ContDynamics.LinearSys.Operations.VerifyInputOuterFloat
public import CORALean.ContDynamics.LinearSys.Operations.VerifyInputSolutionFloat
public import CORALean.ContDynamics.LinearSys.Operations.VerifyCurvatureUpFloat
public import CORALean.ContDynamics.LinearSys.Operations.VerifySupportDownFloat
public import CORALean.ContDynamics.LinearSys.Operations.VerifySupportUpFloat
public import CORALean.ContSet.Interval.Float.Operations.Materialise
public import CORALean.Global.Float.HalfRounded
public import CORALean.Global.Float.Exp
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `LinearSys.verifySupportPassFloat`, one pass of CORA's `priv_verifyRA_supportFunc`, made sound

`N` steps of `Δt` for `ẋ = Ax + u`, `u(t) ∈ u₀ + M [-1, 1]^p`, from `X₀ = ⟨c, G⟩` against
`ℓ_q x ≤ d_q`. CORA's `ℓ_{k+1} = ℓ_k e^{AΔt}` uses a point `expm`; here `ℓ̃_{k+1} = ℓ̃_k D̃`
(`MatExp.expBallFloat`) errs by at most `Y acc_k`, `acc_0 = E₀`, `acc_{k+1} = f acc_k + δ_k`, with
`Y ≥ κ`, `f ≥ e^{μ⁺Δt}`. A time point gets CORA's distance from above and below, a step the larger
end plus the curvature. The input (`LinearSys.verifyInputSolutionFloat`) adds along `ℓ̃_i`, `i < k`,
the constant part's `w` (`Pu`) from above and below, the varying part's outer support (`overPU`)
over the step, its inner one (`underPU`) to the falsification, `G u₀` to the curvature. A step below
`0` is verified, a time point within `T` above `0` falsifies, the first in CORA's scan order.

## Inputs
* `A` – float system matrix
* `s` – positive float scales
* `c` – float center of the initial set
* `G` – float generators of the initial set
* `v` – float upper bound of `|c| + Σⱼ |gⱼ|`
* `βX` – float bound of the scaled entries of the initial set
* `κ` – float factor of the balanced growth bound `κ e^{tμ}` of `e^{tA}`
* `μ` – float rate of that bound
* `u₀` – float box of the constant input, as a column
* `MU` – float box of the generators of the input
* `ℓ₀` – float rows of the halfspaces
* `E₀` – float bounds of the weighted errors of the rows
* `d` – float offsets of the halfspaces
* `Δt` – float step size
* `N` – number of steps
* `T` – horizon of the falsification
* `req` – whether a row is required at a time; default: always

## Output
* not converged, no growth bound, the first falsifying time point, or the verified flags per step
-/

-- Authors:       Claude Opus 5.5
-- Written:       17-November-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m p r : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The input's terms along `ℓ̃_k` with the error `E`: `ℓ' w` from above and below, `ℓ' g` from
above, the outer and the held inner support of one step's varying input. -/
@[step_of LinearSys.verifySupportPassFloat]
def LinearSys.step_verifySupportInputFloat (I : LinearSys.VerifyInputSolution 𝕋 n p)
    (g : Interval (Mat 𝕋 n 1)) (βw βg βU : 𝕋) (ℓ : Vec 𝕋 n) (E : 𝕋) : 𝕋 × 𝕋 × 𝕋 × 𝕋 × 𝕋 :=
  (LinearSys.verifyBoxDotUpFloat I.w βw ℓ E, LinearSys.verifyBoxDotDownFloat I.w βw ℓ E,
    LinearSys.verifyBoxDotUpFloat g βg ℓ E, LinearSys.verifyInputOuterFloat I.V I.ρ βU ℓ E,
    LinearSys.verifyInputInnerFloat I.Vs I.ρ βU ℓ E)

/-- Step `k` from the rows `ℓ̃_k`, the error sums `acc_k`, the upper distances at `t_k` and the
input's sums over `i < k` (`ℓ' w` up and down, outer, inner). -/
@[step_of LinearSys.verifySupportPassFloat]
def LinearSys.step_verifySupportStepFloat (s c : Vec 𝕋 n) (G : Mat 𝕋 n m) (βX : 𝕋)
    (wc : Interval (Vec 𝕋 n)) (WG : Interval (Mat 𝕋 n m)) (wr : Vec 𝕋 n) (βF : 𝕋)
    (I : LinearSys.VerifyInputSolution 𝕋 n p) (g : Interval (Mat 𝕋 n 1)) (βw βg βU : 𝕋)
    (D : Mat 𝕋 n n) (rD Y f : 𝕋) (d : Vec 𝕋 r) (ℓ : Mat 𝕋 r n)
    (acc aff cw cwd cov cin : Vec 𝕋 r) : LinearSys.VerifySupportStepData 𝕋 r n :=
  let E := fun q => mulUp Y (acc q)                                    -- the errors at t_k
  let cb := fun q => LinearSys.verifyCurvatureUpFloat wc WG wr βF (ℓ q) (E q)
  let inp := fun q => LinearSys.step_verifySupportInputFloat I g βw βg βU (ℓ q) (E q)
  let cw' := (Interval.point fun q => addUp (cw q) (inp q).1).materialise.sup  -- Σ_{i≤k} ℓ'w
  let cwd' := (Interval.point fun q => addDown (cwd q) (inp q).2.1).materialise.sup
  let cov' := (Interval.point fun q => addUp (cov q) (inp q).2.2.2.1).materialise.sup
  let cin' := (Interval.point fun q => addDown (cin q) (inp q).2.2.2.2).materialise.sup
  let ℓUp := (Interval.point fun q j => dotUp (ℓ q) fun i => D i j).materialiseMat.sup
  let ℓDn := fun q j => dotDown (ℓ q) fun i => D i j                   -- ℓ̃_k D̃ from below
  let gap := fun q => sumUp fun j => mulUp (subUp (ℓUp q j) (ℓDn q j)) (s j)
  let δ := fun q => addUp (mulUp (sumUp fun j => mulUp (absolute (ℓ q j)) (s j)) rD) (gap q)
  -- the error of ℓ̃_{k+1}: the one before grown over the step, and the step's own
  let acc' := (Interval.point fun q => addUp (mulUp f (acc q)) (δ q)).materialise.sup
  let E' := fun q => mulUp Y (acc' q)
  let aff' := (Interval.point fun q =>                                 -- the distances at t_{k+1}
    subUp (addUp (LinearSys.verifySupportUpFloat c G βX (ℓUp q) (E' q)) (cw' q)) (d
        q)).materialise.sup
  let low := fun q => subDown (addDown (addDown
    (LinearSys.verifySupportDownFloat c G βX (ℓUp q) (E' q)) (cwd' q)) (cin' q)) (d q)
  let flag := fun q => ltStrict (addUp (addUp (addUp (maximum (aff q) (aff' q)) (cb q))
    (inp q).2.2.1) (cov' q)) zero
  ⟨E', cb, fun q => (inp q).2.2.1, cw', cwd', cov', cin', ℓUp, acc', aff', low, flag⟩

/-- The steps `k, …, k + fuel - 1` from the state `step_verifySupportStepFloat` reads, the flags of
the steps so far (latest first). -/
@[step_of LinearSys.verifySupportPassFloat]
def LinearSys.step_verifySupportStepsFloat (s c : Vec 𝕋 n) (G : Mat 𝕋 n m) (βX : 𝕋)
    (wc : Interval (Vec 𝕋 n)) (WG : Interval (Mat 𝕋 n m)) (wr : Vec 𝕋 n) (βF : 𝕋)
    (I : LinearSys.VerifyInputSolution 𝕋 n p) (g : Interval (Mat 𝕋 n 1)) (βw βg βU : 𝕋)
    (D : Mat 𝕋 n n) (rD Y f : 𝕋) (d : Vec 𝕋 r) (Δt : 𝕋) (T : ℚ) (req : Fin r → ℚ → Bool) :
    ℕ → ℕ → Mat 𝕋 r n → Vec 𝕋 r → Vec 𝕋 r → Vec 𝕋 r → Vec 𝕋 r → Vec 𝕋 r → Vec 𝕋 r →
      List (Fin r → Bool) → LinearSys.VerifySupportOutcome r
  | _, 0, _, _, _, _, _, _, _, flags => .decided flags.reverse
  | k, fuel + 1, ℓ, acc, aff, cw, cwd, cov, cin, flags =>
    let S := LinearSys.step_verifySupportStepFloat s c G βX wc WG wr βF I g βw βg βU D rD Y f d ℓ
      acc aff cw cwd cov cin
    let t : ℚ := ((k + 1 : ℕ) : ℚ) * ToRat.toRat Δt                    -- the step's end
    match (List.finRange r).find? fun q => ltStrict zero (S.low q) && req q t with
    | some q =>
      if ((k + 1 : ℕ) : ℚ) * ToRat.toRat Δt ≤ T then .falsified (k + 1) q
      else LinearSys.step_verifySupportStepsFloat s c G βX wc WG wr βF I g βw βg βU D rD Y f d Δt
        T req
        (k + 1) fuel S.rowsNext S.accNext S.up S.cw S.cwd S.cov S.cin (S.flag :: flags)
    | none =>
      LinearSys.step_verifySupportStepsFloat s c G βX wc WG wr βF I g βw βg βU D rD Y f d Δt
        T req
        (k + 1) fuel S.rowsNext S.accNext S.up S.cw S.cwd S.cov S.cin (S.flag :: flags)

/-- The records of the steps `step_verifySupportStepsFloat` makes from the same state: all `fuel`,
or those up to the one that falsifies. -/
@[step_of LinearSys.verifySupportPassFloat]
def LinearSys.step_verifySupportRecordsFloat (s c : Vec 𝕋 n) (G : Mat 𝕋 n m) (βX : 𝕋)
    (wc : Interval (Vec 𝕋 n)) (WG : Interval (Mat 𝕋 n m)) (wr : Vec 𝕋 n) (βF : 𝕋)
    (I : LinearSys.VerifyInputSolution 𝕋 n p) (g : Interval (Mat 𝕋 n 1)) (βw βg βU : 𝕋)
    (D : Mat 𝕋 n n) (rD Y f : 𝕋) (d : Vec 𝕋 r) (Δt : 𝕋) (T : ℚ) (req : Fin r → ℚ → Bool) :
    ℕ → ℕ → Mat 𝕋 r n → Vec 𝕋 r → Vec 𝕋 r → Vec 𝕋 r → Vec 𝕋 r → Vec 𝕋 r → Vec 𝕋 r →
      List (LinearSys.VerifySupportStepData 𝕋 r n)
  | _, 0, _, _, _, _, _, _, _ => []
  | k, fuel + 1, ℓ, acc, aff, cw, cwd, cov, cin =>
    let S := LinearSys.step_verifySupportStepFloat s c G βX wc WG wr βF I g βw βg βU D rD Y f d ℓ
      acc aff cw cwd cov cin
    S :: if (((List.finRange r).find? fun q => ltStrict zero (S.low q)
            && req q (((k + 1 : ℕ) : ℚ) * ToRat.toRat Δt)).isSome
        && decide (((k + 1 : ℕ) : ℚ) * ToRat.toRat Δt ≤ T)) then []
      else LinearSys.step_verifySupportRecordsFloat s c G βX wc WG wr βF I g βw βg βU D rD Y f d Δt
        T req (k + 1) fuel S.rowsNext S.accNext S.up S.cw S.cwd S.cov S.cin

/-- The growth of an error over one step, `≥ e^{μ⁺Δt}` for `a ≥ μ⁺Δt`: exactly one where the rate
is not positive. -/
@[step_of LinearSys.verifySupportPassFloat]
def LinearSys.step_verifySupportGrowthStepFloat (μ a : 𝕋) : 𝕋 :=
  if le μ zero then one else expUp 30 a

/-- The input's boxes at `Δt`: none without an input, else `LinearSys.verifyInputSolutionFloat`,
and the box of `G u₀` (none without a constant input). -/
@[step_of LinearSys.verifySupportPassFloat]
def LinearSys.step_verifySupportInputBoxesFloat (A : Mat 𝕋 n n) (s : Vec 𝕋 n) (Δt : 𝕋)
    (u₀ : Interval (Mat 𝕋 n 1)) (MU : Interval (Mat 𝕋 n p)) :
    Option (LinearSys.VerifyInputSolution 𝕋 n p × Interval (Mat 𝕋 n 1)) :=
  let isZero := fun x : 𝕋 => le x zero && le zero x
  let hasU := !(List.finRange n).all fun l => isZero (u₀.inf l 0) && isZero (u₀.sup l 0)
  let hasM := !(List.finRange n).all fun l => (List.finRange p).all fun c =>
    isZero (MU.inf l c) && isZero (MU.sup l c)
  let I := if hasU || hasM then LinearSys.verifyInputSolutionFloat A s Δt u₀ MU
    else some ⟨Interval.point fun _ _ => zero, [], Interval.point fun _ _ => zero, fun _ => zero⟩
  let g := if hasU then (MatExp.verifyCorrectionInputFloat A s Δt).map fun G =>
      (Interval.matMul G.2 u₀).materialiseMat
    else some (Interval.point fun _ _ => zero)
  match I, g with
  | some I, some g => some (I, g)
  | _, _ => none


/-- The constants of a pass at `Δt`, handed to `run`; `notConverged` where a matrix is not
enclosed, `noBound` where the step or the growth bound is unusable. -/
@[step_of LinearSys.verifySupportPassFloat]
def LinearSys.step_verifySupportSetupFloat {α : Type} (A : Mat 𝕋 n n) (s c : Vec 𝕋 n)
    (G : Mat 𝕋 n m) (v : Vec 𝕋 n) (βX κ μ : 𝕋) (u₀ : Interval (Mat 𝕋 n 1))
    (MU : Interval (Mat 𝕋 n p)) (ℓ₀ : Mat 𝕋 r n) (E₀ d : Vec 𝕋 r) (Δt : 𝕋)
    (notConverged noBound : α)
    (run : Interval (Vec 𝕋 n) → Interval (Mat 𝕋 n m) → Vec 𝕋 n → 𝕋 →
      LinearSys.VerifyInputSolution 𝕋 n p → Interval (Mat 𝕋 n 1) → 𝕋 → 𝕋 → 𝕋 → Mat 𝕋 n n →
      𝕋 → 𝕋 → 𝕋 → Vec 𝕋 r → α) : α :=
  match MatExp.verifyCorrectionStateFloat A s Δt with
  | none => notConverged
  | some (_, F) =>
  match MatExp.expBallFloat A s Δt with
  | none => notConverged
  | some (D, rD) =>
  match LinearSys.step_verifySupportInputBoxesFloat A s Δt u₀ MU with
  | none => notConverged
  | some (I, g) =>
  let Fc := (Interval.point fun j k =>                                   -- F's center
    addUp (F.inf j k) (halfUp (subUp (F.sup j k) (F.inf j k)))).materialiseMat.sup
  let Fr := (Interval.point fun j k =>                                   -- F's radius about it
    maximum (subUp (F.sup j k) (Fc j k)) (subUp (Fc j k) (F.inf j k))).materialiseMat.sup
  let wc : Interval (Vec 𝕋 n) := (⟨mulVecDown Fc c, mulVecUp Fc c⟩ : Interval _).materialise
  let WG : Interval (Mat 𝕋 n m) := (⟨matMulDown Fc G, matMulUp Fc G⟩ : Interval _).materialiseMat
  let wr := (Interval.point (mulVecUp Fr v)).materialise.sup             -- ≥ F_r v
  let Fm := fun j k => addUp (absolute (Fc j k)) (Fr j k)                -- ≥ |F|
  let βF := maximum zero (maximumOver fun i => divUp (mulVecUp Fm v i) (s i))
  let βw := maximum zero (maximumOver fun l =>                          -- ≥ |w_l| / s_l
    divUp (sumUp fun c => I.w.magnitudeMat l c) (s l))
  let βg := maximum zero (maximumOver fun l => divUp (sumUp fun c => g.magnitudeMat l c) (s l))
  let βU := maximum zero (maximumOver fun l => divUp (addUp (I.V.foldl (fun acc X =>
    addUp acc (sumUp fun c => X.magnitudeMat l c)) zero) (I.ρ l)) (s l))  -- the varying input's
  let a := mulUp (maximum μ zero) Δt                                    -- ≥ μ⁺ Δt
  if ltStrict zero Δt && le a ((fun x => addDown x x)^[29] one) then
    let Y := maximum one κ
    let f := LinearSys.step_verifySupportGrowthStepFloat μ a             -- ≥ e^{μ⁺ Δt}
    let aff₀ := (Interval.point fun q =>                                 -- the distances at t_0
      subUp (addUp (LinearSys.verifySupportUpFloat c G βX (ℓ₀ q) (mulUp Y (E₀ q))) zero)
        (d q)).materialise.sup
    run wc WG wr βF I g βw βg βU D rD Y f aff₀
  else noBound


-- =====================================  MAIN DEFINITION  ====================================== --

/-- One pass from `ℓ₀`: its outcome, and, computed only when asked for, its constants at `Δt` and
the records of its `N` steps, `none` where it could not run. -/
def LinearSys.verifySupportPassFloat (A : Mat 𝕋 n n) (s c : Vec 𝕋 n) (G : Mat 𝕋 n m)
    (v : Vec 𝕋 n) (βX κ μ : 𝕋) (u₀ : Interval (Mat 𝕋 n 1)) (MU : Interval (Mat 𝕋 n p))
    (ℓ₀ : Mat 𝕋 r n) (E₀ d : Vec 𝕋 r) (Δt : 𝕋) (N : ℕ) (T : ℚ)
    (req : Fin r → ℚ → Bool := fun _ _ => true) :
    LinearSys.VerifySupportOutcome r × (Unit → Option (LinearSys.VerifySupportPassData 𝕋 r n)) :=
  (LinearSys.step_verifySupportSetupFloat A s c G v βX κ μ u₀ MU ℓ₀ E₀ d Δt .notConverged .noBound
    fun wc WG wr βF I g βw βg βU D rD Y f aff₀ =>
    LinearSys.step_verifySupportStepsFloat s c G βX wc WG wr βF I g βw βg βU D rD Y f d Δt T req 0 N
      ℓ₀ E₀ aff₀ (fun _ => zero) (fun _ => zero) (fun _ => zero) (fun _ => zero) [],
  fun _ => LinearSys.step_verifySupportSetupFloat A s c G v βX κ μ u₀ MU ℓ₀ E₀ d Δt none none
    fun wc WG wr βF I g βw βg βU D rD Y f aff₀ =>
    some ⟨rD, Y, f, βF, βw, βg, βU, fun q => mulUp Y (E₀ q), aff₀,            -- the values at t_0
      LinearSys.step_verifySupportRecordsFloat s c G βX wc WG wr βF I g βw βg βU D rD Y f d Δt T
        req 0 N ℓ₀ E₀ aff₀ (fun _ => zero) (fun _ => zero) (fun _ => zero) (fun _ => zero)⟩)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
