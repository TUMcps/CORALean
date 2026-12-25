module

public import CORALean.ContDynamics.LinearSys.Definitions.VerifySupportResult
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.BalanceScalesFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.EnergyGrowthFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.LogNormUpFloat
public import CORALean.ContDynamics.LinearSys.Operations.VerifySupportPassFloat
public import CORALean.ContDynamics.LinearSys.Operations.VerifyTimeSetdiff
public import CORALean.ContSet.Interval.Float.Operations.MatMul
public import CORALean.Global.Float.IntRound

@[expose] public section

/-!
# `LinearSys.verifySupportFuncFloat`, CORA's `priv_verifyRA_supportFunc`, made sound

Reach-avoid verification of `ẋ = Ax + B u`, `u(t) ∈ ⟨u_c, G_U⟩`, `y = C x` from `X₀ = ⟨c, G⟩`
against `(C_s y)_q ≤ d_q` over `[0, t_f]`. The step starts at `t_f / steps`; a pass
(`LinearSys.verifySupportPassFloat`) that cannot enclose its matrices shrinks it by `shrink`; one
that falsifies stops; otherwise the horizon shrinks to the last unverified time and the step by
`shrink`, down to `minStep`. CORA's `100` and `0.2` round, and steps that end past `t_f` accept no
violation there; the defaults `128` and `1/4` are exact.
For soundness `C_s C`, `B u_c` and `B G_U` are bracketed (the rows' error is `E₀`), the times exact,
no unverified time is dropped (`LinearSys.verifyTimeSetdiff`), `X₀` is checked from below.

## Inputs
* `A` – float system matrix
* `c` – float center of the initial set
* `G` – float generators of the initial set
* `Bm` – float input matrix
* `uc` – float center of the input set
* `GU` – float generators of the input set
* `Cs` – float rows of the halfspaces in the output
* `Cm` – float output matrix
* `d` – float offsets of the halfspaces
* `tFinal` – float time horizon
* `minStep` – float smallest step size
* `fuel` – largest number of passes
* `cands` – rates to try for the growth bound, each with a weight or none; default: `1/t_f`
* `steps` – number of steps of the first pass
* `shrink` – factor of the step size from pass to pass
* `window` – per row the closed time window it is required in; default: `[0, t_f]`

## Output
* the verdict and CORA's statistics of the run
-/

-- Authors:       Claude Opus 5.5, Claude Opus 5.6
-- Written:       17-November-2026
-- Last update:   23-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m p r q k : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- A pass's verified steps leave the unverified times: step `k` of `Δt` is `[kΔt, (k+1)Δt]`. -/
@[step_of LinearSys.verifySupportFuncFloat]
def LinearSys.step_verifySupportUnsat (Δt : ℚ) (flags : List (Fin r → Bool))
    (U : Fin r → List (ℚ × ℚ)) : Fin r → List (ℚ × ℚ) :=
  let V := Vector.ofFn fun q => (flags.zipIdx).foldl (fun W f =>
    if f.1 q then LinearSys.verifyTimeSetdiff W (f.2 * Δt) ((f.2 + 1) * Δt) else W) (U q)
  fun q => V[q.val]'q.isLt

/-- The growth bound `‖S⁻¹e^{tA}S‖ ≤ κ e^{tμ}`: that of the first accepted candidate, a rate with a
weight or, without one, the energy weight's; `κ = 1` and the log norm if none is. No candidates
stand for the rate `1/t_f` alone. -/
@[step_of LinearSys.verifySupportFuncFloat]
def LinearSys.step_verifySupportGrowth (A : Mat 𝕋 n n) (s : Vec 𝕋 n) (tFinal : 𝕋)
    (cands : List (𝕋 × Option (Mat 𝕋 n n))) : 𝕋 × 𝕋 :=
  let cands := if cands.isEmpty then [(divUp one tFinal, none)] else cands
  let accepted := cands.findSome? fun (ρ, P) => (match P with
    | some P => MatExp.energyGrowthOfWeightFloat A s ρ n P
    | none => MatExp.energyGrowthFloat A s ρ).map fun κ => (κ, ρ)
  accepted.getD (one, MatExp.logNormUpFloat A s)

/-- The passes from `Δt` while `fuel` lasts, with the unverified times `U` up to `tf`. -/
@[step_of LinearSys.verifySupportFuncFloat]
def LinearSys.step_verifySupportLoop (A : Mat 𝕋 n n) (s c : Vec 𝕋 n) (G : Mat 𝕋 n m)
    (v : Vec 𝕋 n) (βX κ μ : 𝕋) (u₀ : Interval (Mat 𝕋 n 1)) (MU : Interval (Mat 𝕋 n k))
    (ℓ₀ : Mat 𝕋 r n) (E₀ d : Vec 𝕋 r) (T : ℚ) (minStep shrink : 𝕋)
    (req : Fin r → ℚ → Bool) :
    ℕ → 𝕋 → (Fin r → List (ℚ × ℚ)) → ℚ → ℕ → LinearSys.VerifySupportResult 𝕋 r n
  | 0, Δt, _, _, it => ⟨none, it, Δt, 0, none, [], κ, μ⟩
  | fuel + 1, Δt, U, tf, it =>
    let N := ⌈tf / ToRat.toRat Δt⌉₊                                      -- the steps to tf
    let P := LinearSys.verifySupportPassFloat A s c G v βX κ μ u₀ MU ℓ₀ E₀ d Δt N T req
    let trace := fun _ : Unit =>                                        -- the pass, on demand
      (⟨Δt, N, P.1, P.2 ()⟩ : LinearSys.VerifySupportPassTrace 𝕋 r n)
    match P.1 with
    | .notConverged =>
      let R := LinearSys.step_verifySupportLoop A s c G v βX κ μ u₀ MU ℓ₀ E₀ d T minStep shrink
        req fuel (mulUp Δt shrink) U tf (it + 1)
      ⟨R.verdict, R.iterations, R.timeStep, R.nrSteps, R.falsification, trace :: R.passes, κ, μ⟩
    | .noBound => ⟨none, it + 1, Δt, N, none, [trace], κ, μ⟩                 -- nothing to shrink to
    | .falsified k q =>                                                 -- at the time k Δt
      ⟨some false, it + 1, Δt, N, some ((k : ℚ) * ToRat.toRat Δt, q), [trace], κ, μ⟩
    | .decided flags =>                              -- drop the steps that hold, then refine
      let U' := LinearSys.step_verifySupportUnsat (ToRat.toRat Δt) flags U
      if (List.finRange r).all fun q => (U' q).isEmpty then
        ⟨some true, it + 1, Δt, N, none, [trace], κ, μ⟩
      else
        let tf' := (List.finRange r).foldl (fun t q => (U' q).foldl (fun t iv => max t iv.2) t) 0
        let Δt' := mulUp Δt shrink
        if ltStrict Δt' minStep then ⟨none, it + 1, Δt, N, none, [trace], κ, μ⟩
        else
          let R := LinearSys.step_verifySupportLoop A s c G v βX κ μ u₀ MU ℓ₀ E₀ d T minStep
            shrink req fuel Δt' U' tf' (it + 1)
          ⟨R.verdict, R.iterations, R.timeStep, R.nrSteps, R.falsification, trace :: R.passes,
            κ, μ⟩


-- =====================================  MAIN DEFINITION  ====================================== --

/-- CORA's `priv_verifyRA_supportFunc` for `ẋ = Ax + Bu`: the run constants, the initial set's
check, the first step size, then the passes. Row `q` is required in `window q` only. -/
def LinearSys.verifySupportFuncFloat (A : Mat 𝕋 n n) (c : Vec 𝕋 n) (G : Mat 𝕋 n m)
    (Bm : Mat 𝕋 n q) (uc : Vec 𝕋 q) (GU : Mat 𝕋 q k) (Cs : Mat 𝕋 r p) (Cm : Mat 𝕋 p n) (d : Vec 𝕋
        r) (tFinal minStep : 𝕋) (fuel : ℕ) (cands : List (𝕋 × Option (Mat 𝕋 n n)) := [])
    (steps : ℕ := 128) (shrink : 𝕋 := half (half one))
    (window : Fin r → ℚ × ℚ := fun _ => (0, ToRat.toRat tFinal)) :
    LinearSys.VerifySupportResult 𝕋 r n :=
  let s := (MatExp.balanceScalesFloat A).sup                                   -- the scales
  let g := LinearSys.step_verifySupportGrowth A s tFinal cands                 -- κ e^{tμ}
  let v := (Interval.point fun i =>                                      -- ≥ |c| + Σⱼ |gⱼ|
    addUp (absolute (c i)) (sumUp fun j => absolute (G i j))).materialise.sup
  let βX := maximum zero (maximumOver fun i => divUp (v i) (s i))      -- ≥ |xᵢ|/sᵢ over X₀
  let L := (Interval.matMul (Interval.point Cs) (Interval.point Cm)).materialiseMat -- [C_s C]
  let ℓ₀ := L.sup                                                        -- the rows
  let E₀ := (Interval.point fun q =>                                     -- their errors
    sumUp fun j => mulUp (subUp (L.sup q j) (L.inf q j)) (s j)).materialise.sup
  let u₀ : Interval (Mat 𝕋 n 1) :=                                       -- [B u_c]
    (⟨matMulDown Bm fun j _ => uc j, matMulUp Bm fun j _ => uc j⟩ : Interval _).materialiseMat
  let MU : Interval (Mat 𝕋 n k) := (⟨matMulDown Bm GU, matMulUp Bm GU⟩ : Interval _).materialiseMat
  let T := ToRat.toRat tFinal
  if !(List.finRange n).all fun i => ltStrict zero (s i) then
    ⟨none, 0, zero, 0, none, [], g.1, g.2⟩ else
  -- the part of each window within the horizon; a window without one gives no verdict
  let U₀ : Fin r → List (ℚ × ℚ) := fun q => [(max (window q).1 0, min (window q).2 T)]
  if !(List.finRange r).all fun q => max (window q).1 0 ≤ min (window q).2 T then
    ⟨none, 0, zero, 0, none, [], g.1, g.2⟩ else
  let req : Fin r → ℚ → Bool := fun q t => (window q).1 ≤ t && t ≤ (window q).2
  match (List.finRange r).find? fun q => req q 0 &&                      -- X₀ itself
      ltStrict zero (subDown (LinearSys.verifySupportDownFloat c G βX (ℓ₀ q) (E₀ q)) (d q)) with
  | some q => ⟨some false, 0, zero, 0, some (0, q), [], g.1, g.2⟩
  | none =>
    let Δt := divUp tFinal (nsmulUp steps one)                           -- t_f / steps
    LinearSys.step_verifySupportLoop A s c G v βX g.1 g.2 u₀ MU ℓ₀ E₀ d T minStep shrink req fuel
      Δt U₀ T 0

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
