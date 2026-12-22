module

public import CORALean.ContDynamics.LinearSys.Definitions.KrylovTrackStep
public import CORALean.ContDynamics.LinearSys.Operations.VerifyKrylovWindowsFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.BalanceScalesFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.ExpBallFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.VerifyCorrectionStateFloat
public import CORALean.ContSet.Conversion.Float.Operations.Interval_to_Zonotope
public import CORALean.ContSet.Interval.Float.Operations.Materialise
public import CORALean.ContSet.Interval.Float.Operations.MaterialiseMat
public import CORALean.ContSet.Interval.Float.Operations.MulHi
public import CORALean.ContSet.Interval.Float.Operations.MulLo
public import CORALean.ContSet.Zonotope.Float.Operations.LinComb
public import CORALean.ContSet.Zonotope.Float.Operations.OfEntryBounds
public import CORALean.ContSet.Zonotope.Float.Operations.Plus
public import CORALean.ContSet.Zonotope.Float.Operations.ReduceGirard
public import CORALean.Global.Float.Sqrt
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `LinearSys.reachKrylovSoundFloat`, a Krylov reach that is an enclosure at every sound dtype

The output sets `C x(t)` of `ẋ = Ax + Bu`, `x(0) ∈ ⟨c, G⟩`, `u(t) ∈ ⟨c_U, G_U⟩` over `N` steps
of `Δt`, [1, Alg. 2] in floats. The center, every generator and every column of `B` gets restart
windows on `A` (`LinearSys.verifyKrylovWindowsFloat` of `A'`, [2, Thm. 3]); in a window
`P = ν C V` is bracketed outward, `e^{τH} e₁` is iterated in the ball of `e^{HΔt}` and its
curvature lies in the correction matrix. The homogeneous ends are `Zonotope.ofEntryBounds` of
`P ŷ`, over the step their `linComb`; each set gets one box of the errors, the curvature and the
input, whose integrand is boxed per step by the columns' terms times `[c_U - ρ_U, c_U + ρ_U]`. At
round-to-nearest every bracket closes, every rounding error is zero; plans, certificate: tuning.

## Inputs
* `p` – Newton steps per norm
* `q` – squarings of the exponential
* `εb` – breakdown threshold of Arnoldi
* `A` – float system matrix
* `B` – float input matrix
* `C` – float output matrix
* `c` – float center of the initial set
* `G` – float generators of the initial set
* `cU` – float center of the input set
* `GU` – float generators of the input set
* `plans` – the windows' orders and steps per vector: the center, the generators, the columns of `B`
* `cert` – Lyapunov certificate `(P, L, a)` of `A`, if any
* `Δt` – float step size
* `N` – number of steps
* `ρ` – zonotope order of the reduction

## Output
* the output sets at the end of and over every step, or none (a window could not be built, the
  plans end before `N` steps, `Δt ≤ 0` or `q = 0`)

## References

* [1] [M. Althoff. "Reachability Analysis of Large Linear Systems with Uncertain Inputs in the
      Krylov Subspace". IEEE Transactions on Automatic Control,
      2020.](../../../../../references/2020/althoff-tac-krylov.md)
* [2] [T. Jawecki, W. Auzinger and O. Koch. "Computable upper error bounds for Krylov approximations
      to matrix exponentials and associated φ-functions". BIT Numerical Mathematics,
      2020.](../../../../../references/2020/jawecki-bit-krylov-error-bounds.md)
-/

-- Authors:       Claude Opus 5.5
-- Written:       21-December-2026
-- Last update:   21-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n m o h u : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- A vector evaluated once and stored, so that its entries are not computed again at every read. -/
@[step_of LinearSys.reachKrylovSoundFloat]
def LinearSys.step_krylovTable {k : ℕ} (v : Vec 𝕋 k) : Vec 𝕋 k :=
  let a : Vector 𝕋 k := Vector.ofFn v
  fun i => a[i.val]'i.isLt

/-- `[a, b]' [c, d]`, from below and above: the sums of the corner products. -/
@[step_of LinearSys.reachKrylovSoundFloat]
def LinearSys.step_krylovDot {k : ℕ} (a b c d : Vec 𝕋 k) : 𝕋 × 𝕋 :=
  (sumDown fun l => Interval.mulLo (a l) (b l) (c l) (d l),
    sumUp fun l => Interval.mulHi (a l) (b l) (c l) (d l))

/-- The larger magnitude of the two ends of entry `l` of a box. -/
@[step_of LinearSys.reachKrylovSoundFloat]
def LinearSys.step_krylovMagnitude {k : ℕ} (I : Interval (Vec 𝕋 k)) (l : Fin k) : 𝕋 :=
  maximum (absolute (I.inf l)) (absolute (I.sup l))

/-- The rows of `[P]` times the box `[lo, hi]`, from below and above. -/
@[step_of LinearSys.reachKrylovSoundFloat]
def LinearSys.step_krylovApply {r k : ℕ} (P : Interval (Mat 𝕋 r k)) (lo hi : Vec 𝕋 k) :
    Interval (Vec 𝕋 r) :=
  (⟨fun i => (LinearSys.step_krylovDot (P.inf i) (P.sup i) lo hi).1,
    fun i => (LinearSys.step_krylovDot (P.inf i) (P.sup i) lo hi).2⟩ :
      Interval (Vec 𝕋 r)).materialise

/-- `Σ_l |[P]_il| w_l` of every row, rounded up: what `[P]` makes of a vector within `w E`. -/
@[step_of LinearSys.reachKrylovSoundFloat]
def LinearSys.step_krylovRowMag {r k : ℕ} (P : Interval (Mat 𝕋 r k)) (w : Vec 𝕋 k) : Vec 𝕋 r :=
  LinearSys.step_krylovTable fun i =>
    sumUp fun l => mulUp (LinearSys.step_krylovMagnitude ⟨P.inf i, P.sup i⟩ l) (w l)

/-- A window's constants at `Δt`: the scales `s` of `H`, the ball `(D̃, r)` of `e^{HΔt}`, the
scaled norm of `D̃`, the correction matrix `[F]` and `g_l ≥ Σ_m |F_lm| s_m`. -/
@[step_of LinearSys.reachKrylovSoundFloat]
def LinearSys.step_krylovSetup (W : LinearSys.VerifyKrylovWindow 𝕋 n) (Δt : 𝕋) :
    Option (Vec 𝕋 W.k × Mat 𝕋 W.k W.k × 𝕋 × 𝕋 × Interval (Mat 𝕋 W.k W.k) × Vec 𝕋 W.k) :=
  let s := MatExp.balanceScalesFloat W.H
  if !(List.finRange W.k).all fun l => ltStrict zero (s l) then none else
  match MatExp.expBallFloat W.H s Δt, MatExp.verifyCorrectionStateFloat W.H s Δt with
  | some (D, rD), some (_, F) =>
    let nD := maximum zero (maximumOver fun l =>                         -- ≥ ‖S⁻¹ D̃ S‖
      sumUp fun j => divUp (mulUp (absolute (D l j)) (s j)) (s l))
    some (s, D, rD, nD, F, LinearSys.step_krylovRowMag F s)
  | _, _ => none

/-- The rows `P = ν C V` of a window, from below and above. -/
@[step_of LinearSys.reachKrylovSoundFloat]
def LinearSys.step_krylovRows (C : Mat 𝕋 o n) (W : LinearSys.VerifyKrylovWindow 𝕋 n) :
    Interval (Mat 𝕋 o W.k) :=
  let d : Interval (Mat 𝕋 o W.k) :=                                       -- C V
    (⟨fun r l => dotDown (C r) fun i => W.V i l, fun r l => dotUp (C r) fun i => W.V i l⟩ :
      Interval (Mat 𝕋 o W.k)).materialiseMat
  (⟨fun r l => Interval.mulLo W.ν W.ν (d.inf r l) (d.sup r l),
    fun r l => Interval.mulHi W.ν W.ν (d.inf r l) (d.sup r l)⟩ :
      Interval (Mat 𝕋 o W.k)).materialiseMat

/-- One step of a vector in its window from the iterate `ŷ` with the scaled error `E`: the boxes
of `P ŷ` and `P ŷ'` with the radii `magS E`, `magS E'`, `ŷ' = D̃ ŷ` rounded up with its error
`E' = (‖D̃‖ + r) E + r ‖ŷ‖ + gap`, the curvature `[P] [F] ŷ` widened by `magG E`, and `err`. -/
@[step_of LinearSys.reachKrylovSoundFloat]
def LinearSys.step_krylovStep {k : ℕ} (P : Interval (Mat 𝕋 o k)) (magS magG err : Vec 𝕋 o)
    (s : Vec 𝕋 k) (D : Mat 𝕋 k k) (rD nD : 𝕋) (F : Interval (Mat 𝕋 k k)) (y : Vec 𝕋 k)
    (E : 𝕋) : LinearSys.KrylovTrackStep 𝕋 o × Vec 𝕋 k × 𝕋 :=
  let Dy : Interval (Vec 𝕋 k) := (⟨mulVecDown D y, mulVecUp D y⟩ : Interval _).materialise
  let y' := Dy.sup                                                       -- ŷ_{i+1}
  let ym := maximumOver fun l => divUp (absolute (y l)) (s l)            -- ≥ ‖S⁻¹ ŷ_i‖
  let gap := maximumOver fun l => divUp (subUp (Dy.sup l) (Dy.inf l)) (s l)
  let E' := maximum E (addUp (addUp (mulUp (addUp nD rD) E) (mulUp rD ym)) gap)  -- E_{i+1}
  let Fy := LinearSys.step_krylovApply F y y                             -- [F] ŷ_i
  let K := LinearSys.step_krylovApply P Fy.inf Fy.sup                    -- [P] [F] ŷ_i
  (⟨LinearSys.step_krylovApply P y y, fun r => mulUp (magS r) E, LinearSys.step_krylovApply P y' y',
    fun r => mulUp (magS r) E', ⟨fun r => subDown (K.inf r) (mulUp (magG r) E),
      fun r => addUp (K.sup r) (mulUp (magG r) E)⟩, err⟩, y', E')

/-- `L` steps of a vector in its window from `ŷ` with the scaled error `E`. -/
@[step_of LinearSys.reachKrylovSoundFloat]
def LinearSys.step_krylovWindowSteps {k : ℕ} (P : Interval (Mat 𝕋 o k)) (magS magG err : Vec 𝕋 o)
    (s : Vec 𝕋 k) (D : Mat 𝕋 k k) (rD nD : 𝕋) (F : Interval (Mat 𝕋 k k)) :
    ℕ → Vec 𝕋 k → 𝕋 → List (LinearSys.KrylovTrackStep 𝕋 o)
  | 0, _, _ => []
  | L + 1, y, E =>
    let r := LinearSys.step_krylovStep P magS magG err s D rD nD F y E
    r.1 :: LinearSys.step_krylovWindowSteps P magS magG err s D rD nD F L r.2.1 r.2.2

/-- The steps of a vector through its windows in order, `rem` steps left: each window from `e₁`
with no error, for its steps or the steps left; none if the windows end first. -/
@[step_of LinearSys.reachKrylovSoundFloat]
def LinearSys.step_krylovTrack (C : Mat 𝕋 o n) (rows : Vec 𝕋 o) (Δt : 𝕋) :
    List (LinearSys.VerifyKrylovWindow 𝕋 n) → ℕ → Option (List (LinearSys.KrylovTrackStep 𝕋 o))
  | _, 0 => some []
  | [], _ + 1 => none
  | W :: ws, rem + 1 =>
    match LinearSys.step_krylovSetup W Δt with
    | none => none
    | some (s, D, rD, nD, F, g) =>
      let P := LinearSys.step_krylovRows C W                             -- ν C V
      let err := LinearSys.step_krylovTable fun r => mulUp (rows r) W.err  -- |C_r| err
      let L := min W.steps (rem + 1)
      let e₁ : Vec 𝕋 W.k := fun l => if l.val = 0 then one else zero
      (LinearSys.step_krylovTrack C rows Δt ws (rem + 1 - L)).map
        (LinearSys.step_krylovWindowSteps P (LinearSys.step_krylovRowMag P s)
          (LinearSys.step_krylovRowMag P g) err s D rD nD F L e₁ zero ++ ·)

/-- What a zero vector contributes to a step: nothing. -/
@[step_of LinearSys.reachKrylovSoundFloat]
def LinearSys.step_krylovZeroStep : LinearSys.KrylovTrackStep 𝕋 o :=
  ⟨⟨fun _ => zero, fun _ => zero⟩, fun _ => zero, ⟨fun _ => zero, fun _ => zero⟩, fun _ => zero,
    ⟨fun _ => zero, fun _ => zero⟩, fun _ => zero⟩

/-- The `N` steps of the vector `v` on its plan: zero steps for a zero vector, else its windows
on `A` and its steps through them. -/
@[step_of LinearSys.reachKrylovSoundFloat]
def LinearSys.step_krylovVector (p q : ℕ) (εb : 𝕋) (A : Mat 𝕋 n n) (C : Mat 𝕋 o n)
    (rows : Vec 𝕋 o) (cert : Option (Mat 𝕋 n n × Mat 𝕋 n n × 𝕋)) (Δt : 𝕋) (N : ℕ)
    (v : Vec 𝕋 n) (plan : List (ℕ × ℕ)) : Option (List (LinearSys.KrylovTrackStep 𝕋 o)) :=
  if (List.finRange n).all fun i => le (v i) zero && le zero (v i) then
    some (List.replicate N LinearSys.step_krylovZeroStep)
  else (LinearSys.verifyKrylovWindowsFloat p q εb (fun i j => A j i) v Δt plan cert).bind
    fun ws => LinearSys.step_krylovTrack C rows Δt ws N

/-- The box of what an input column's outputs take over the step: both ends with their errors,
the curvature and the window's error. -/
@[step_of LinearSys.reachKrylovSoundFloat]
def LinearSys.step_krylovTerm (R : LinearSys.KrylovTrackStep 𝕋 o) : Interval (Vec 𝕋 o) :=
  ⟨fun r => subDown (addDown (minimum (subDown (R.start.inf r) (R.startErr r))
      (subDown (R.stop.inf r) (R.stopErr r))) (R.curv.inf r)) (R.err r),
    fun r => addUp (addUp (maximum (addUp (R.start.sup r) (R.startErr r))
      (addUp (R.stop.sup r) (R.stopErr r))) (R.curv.sup r)) (R.err r)⟩

/-- A radius `errOf` of the center's step plus those of the generators' steps, rounded up. -/
@[step_of LinearSys.reachKrylovSoundFloat]
def LinearSys.step_krylovErrSum (rc : LinearSys.KrylovTrackStep 𝕋 o)
    (rg : Fin h → LinearSys.KrylovTrackStep 𝕋 o)
    (errOf : LinearSys.KrylovTrackStep 𝕋 o → Vec 𝕋 o) : Vec 𝕋 o :=
  LinearSys.step_krylovTable fun r => addUp (errOf rc r) (sumUp fun i => errOf (rg i) r)

/-- The homogeneous set at one end of the step, without the iterates' errors: the zonotope of the
boxes `box` of the center and the generators. -/
@[step_of LinearSys.reachKrylovSoundFloat]
def LinearSys.step_krylovEnd (rc : LinearSys.KrylovTrackStep 𝕋 o)
    (rg : Fin h → LinearSys.KrylovTrackStep 𝕋 o)
    (box : LinearSys.KrylovTrackStep 𝕋 o → Interval (Vec 𝕋 o)) : Zonotope (Vec 𝕋 o) :=
  Zonotope.ofEntryBounds (box rc).inf (box rc).sup (fun r i => (box (rg i)).inf r)
    (fun r i => (box (rg i)).sup r) ⟨fun _ => zero, fun _ => zero⟩

/-- The sets of step `j` from its steps of the center `rc`, the generators `rg` and the columns
`rb`, and the input's sums `[Ilo, Ihi]` of the steps before; the sums after it. -/
@[step_of LinearSys.reachKrylovSoundFloat]
def LinearSys.step_krylovSets (cU ρU : Vec 𝕋 m) (Δt : 𝕋) (ρ : ℕ)
    (rc : LinearSys.KrylovTrackStep 𝕋 o) (rg : Fin h → LinearSys.KrylovTrackStep 𝕋 o)
    (rb : Fin m → LinearSys.KrylovTrackStep 𝕋 o) (Ilo Ihi : Vec 𝕋 o) :
    (Zonotope (Vec 𝕋 o) × Zonotope (Vec 𝕋 o)) × Vec 𝕋 o × Vec 𝕋 o :=
  -- 1. the homogeneous sets at the start and at the end of the step
  let Zs := LinearSys.step_krylovEnd rc rg (·.start)
  let Ze := LinearSys.step_krylovEnd rc rg (·.stop)
  -- 2. the integrand of the input over the step, `u_l ∈ [c_U,l - ρ_U,l, c_U,l + ρ_U,l]`
  let T := fun l => LinearSys.step_krylovTerm (rb l)
  let J : Interval (Vec 𝕋 o) := (⟨fun r => sumDown fun l =>
      subDown (Interval.mulLo ((T l).inf r) ((T l).sup r) (cU l) (cU l))
        (mulUp (LinearSys.step_krylovMagnitude (T l) r) (ρU l)),
    fun r => sumUp fun l => addUp (Interval.mulHi ((T l).inf r) ((T l).sup r) (cU l) (cU l))
        (mulUp (LinearSys.step_krylovMagnitude (T l) r) (ρU l))⟩ : Interval _).materialise
  -- 3. the input's solution at a time of the step: the sums so far and the step up to it
  let U : Interval (Vec 𝕋 o) := ⟨fun r => addDown (Ilo r) (mulDown Δt (minimum (J.inf r) zero)),
    fun r => addUp (Ihi r) (mulUp Δt (maximum (J.sup r) zero))⟩
  -- 4. the radii of the windows' and the iterates' errors, the curvature (a generator's `[-1, 1]`)
  let κ := LinearSys.step_krylovErrSum rc rg (·.err)
  let ρs := LinearSys.step_krylovErrSum rc rg (·.startErr)
  let ρe := LinearSys.step_krylovErrSum rc rg (·.stopErr)
  let K : Interval (Vec 𝕋 o) :=
    ⟨fun r => subDown (rc.curv.inf r) (sumUp fun i => LinearSys.step_krylovMagnitude (rg i).curv r),
      fun r => addUp (rc.curv.sup r) (sumUp fun i => LinearSys.step_krylovMagnitude (rg i).curv r)⟩
  -- one box per set: the input, the errors (over the step the worse end's) and the curvature
  let tp : Interval (Vec 𝕋 o) := ⟨fun r => subDown (U.inf r) (addUp (κ r) (ρe r)),
    fun r => addUp (U.sup r) (addUp (κ r) (ρe r))⟩
  let ti : Interval (Vec 𝕋 o) :=
    ⟨fun r => addDown (subDown (U.inf r) (addUp (κ r) (maximum (ρs r) (ρe r)))) (K.inf r),
      fun r => addUp (addUp (U.sup r) (addUp (κ r) (maximum (ρs r) (ρe r)))) (K.sup r)⟩
  -- 5. the sets at the end of and over the step, reduced; the input's sums with this step
  ((Zonotope.reduceGirard (Ze.plus (Interval.zonotope tp)) ρ,
      Zonotope.reduceGirard ((Zs.linComb Ze).plus (Interval.zonotope ti)) ρ),
    LinearSys.step_krylovTable fun r => addDown (Ilo r) (mulDown Δt (J.inf r)),
    LinearSys.step_krylovTable fun r => addUp (Ihi r) (mulUp Δt (J.sup r)))

/-- The steps `j, j + 1, …` of the tracks, `L` of them, with the input's sums so far and the
sets so far (latest first). -/
@[step_of LinearSys.reachKrylovSoundFloat]
def LinearSys.step_krylovSteps (cU ρU : Vec 𝕋 m) (Δt : 𝕋) (ρ : ℕ)
    (tc : Array (LinearSys.KrylovTrackStep 𝕋 o))
    (tg tb : Array (Array (LinearSys.KrylovTrackStep 𝕋 o))) :
    ℕ → ℕ → Vec 𝕋 o → Vec 𝕋 o → List (Zonotope (Vec 𝕋 o) × Zonotope (Vec 𝕋 o)) →
      List (Zonotope (Vec 𝕋 o) × Zonotope (Vec 𝕋 o))
  | 0, _, _, _, out => out.reverse
  | L + 1, j, Ilo, Ihi, out =>
    let pick := fun (a : Array (LinearSys.KrylovTrackStep 𝕋 o)) =>
      a.getD j LinearSys.step_krylovZeroStep
    let r := LinearSys.step_krylovSets (h := h) cU ρU Δt ρ (pick tc)
      (fun i => pick (tg.getD i.val #[])) (fun l => pick (tb.getD l.val #[])) Ilo Ihi
    LinearSys.step_krylovSteps cU ρU Δt ρ tc tg tb L (j + 1) r.2.1 r.2.2 (r.1 :: out)


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The output sets at the end of and over each of the `N` steps of `ẋ = Ax + Bu`,
`x(0) ∈ ⟨c, G⟩`, `u(t) ∈ ⟨c_U, G_U⟩`, every vector in its restart windows on `A`. -/
def LinearSys.reachKrylovSoundFloat (p q : ℕ) (εb : 𝕋) (A : Mat 𝕋 n n) (B : Mat 𝕋 n m)
    (C : Mat 𝕋 o n) (c : Vec 𝕋 n) (G : Mat 𝕋 n h) (cU : Vec 𝕋 m) (GU : Mat 𝕋 m u)
    (plans : List (List (ℕ × ℕ))) (cert : Option (Mat 𝕋 n n × Mat 𝕋 n n × 𝕋)) (Δt : 𝕋)
    (N ρ : ℕ) : Option (List (Zonotope (Vec 𝕋 o) × Zonotope (Vec 𝕋 o))) :=
  if !ltStrict zero Δt || q == 0 then none else
  let rows := LinearSys.step_krylovTable fun r => normUp 30 (C r)        -- ≥ ‖C_r‖₂
  let track := fun (v : Vec 𝕋 n) (i : ℕ) =>
    LinearSys.step_krylovVector p q εb A C rows cert Δt N v (plans.getD i [])
  -- 1. the steps of the center, of the generators and of the columns of `B`
  match track c 0, (List.finRange h).mapM (fun i => track (fun r => G r i) (i.val + 1)),
      (List.finRange m).mapM (fun l => track (fun r => B r l) (h + 1 + l.val)) with
  | some tc, some tg, some tb =>
    -- 2. the radii of the input set's box, then the sets step by step
    let ρU := LinearSys.step_krylovTable fun l => sumUp fun k => absolute (GU l k)
    some (LinearSys.step_krylovSteps (h := h) cU ρU Δt ρ tc.toArray (tg.map List.toArray).toArray
      (tb.map List.toArray).toArray N 0 (fun _ => zero) (fun _ => zero) [])
  | _, _, _ => none

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
