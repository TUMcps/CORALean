module

public import CORALean.Global.Float.HalfRounded
public import CORALean.ContDynamics.LinearSys.Definitions.VerifyZonoCurvature
public import CORALean.ContDynamics.LinearSys.Definitions.VerifyZonoLevel
public import CORALean.ContDynamics.LinearSys.Definitions.VerifyZonoStep
public import CORALean.ContDynamics.LinearSys.Krylov.Operations.CarryMinFloat
public import CORALean.ContDynamics.LinearSys.Krylov.Operations.LyapunovCertificateFloat
public import CORALean.ContDynamics.LinearSys.Operations.VerifyGirardReduceFloat
public import CORALean.ContSet.Interval.Float.Operations.MagnitudeMat
public import CORALean.ContSet.Interval.Float.Operations.MatMul
public import CORALean.ContSet.Interval.Float.Operations.MaterialiseMat
public import CORALean.Global.Float.Exp
public import CORALean.Global.Float.Sqrt
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `LinearSys.verifyZonoStepFloat`, one step of the zonotope reach

One step of any size of the reach of `ẋ = Ax + Bu`, `y = Cx`, from the enclosures of its step size
(`LinearSys.verifyZonoLevelFloat`): CORA's step with the errors of its floats carried along. The
state holds the zonotope of the initial set and the constant input, a float `Φ` of `e^{A t_k}`, and
the generators and the box of the varying input's solution, each with a bound of its error in the
scales of `A` and, with a Lyapunov weight, in that weight; the smaller carry counts. The set over
the step is CORA's `linComb` of the two zonotopes with `[F] ⟨c, G⟩` and `[G] u₀` as boxes plus the
errors, the set at the end the carried zonotope with the errors; the input's generators are reduced
within `budget`. With `L.speed` the curvature is `[G] (A ⟨c, G⟩ + u₀)`, the same values.

## Inputs
* `s` – float scales of `A`
* `C` – float output matrix
* `cert` – checked Lyapunov weight of `A`, if any
* `full` – whether the sets are computed, or only the state
* `budget` – 2-norm budget of the reduction of the input's generators
* `L` – enclosures of the step size
* `st` – float state at the start of the step

## Output
* the state after the step, the input's share and the sets; none if the step leaves the weight's
  range
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n m p q : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- `max(0, maxᵢ xᵢ / sᵢ)`, rounded up: `≥ ‖S⁻¹ x‖_∞` for `x ≥ |y|`. -/
@[step_of LinearSys.verifyZonoStepFloat]
def LinearSys.step_verifyScaledVecFloat (s x : Vec 𝕋 n) : 𝕋 :=
  maximum zero (maximumOver fun i => divUp (x i) (s i))

/-- The midpoint of a box and the half-width about it. -/
@[step_of LinearSys.verifyZonoStepFloat]
def LinearSys.step_verifyMidFloat (I : Interval (Vec 𝕋 n)) : Vec 𝕋 n × Vec 𝕋 n :=
  let mid := (Interval.point fun i =>
    addUp (I.inf i) (halfUp (subUp (I.sup i) (I.inf i)))).materialise.sup
  (mid, (Interval.point fun i =>
    maximum (subUp (I.sup i) (mid i)) (subUp (mid i) (I.inf i))).materialise.sup)

/-- The product `M x` as a box, its midpoint and half-width. -/
@[step_of LinearSys.verifyZonoStepFloat]
def LinearSys.step_verifyMulVecFloat (M : Mat 𝕋 q n) (x : Vec 𝕋 n) : Vec 𝕋 q × Vec 𝕋 q :=
  let P := Interval.matMul (Interval.point M) (Interval.point fun l (_ : Fin 1) => x l)
  LinearSys.step_verifyMidFloat ⟨fun l => P.inf l 0, fun l => P.sup l 0⟩

/-- A zonotope from a box of centers and boxes of generators: the midpoints, then the generators
`P`, the half-widths added to the box `rad`. -/
@[step_of LinearSys.verifyZonoStepFloat]
def LinearSys.step_verifyZonoOfBoxesFloat (cen : Interval (Vec 𝕋 n))
    (cols : List (Interval (Vec 𝕋 n))) (P : List (Vec 𝕋 n)) (rad : Vec 𝕋 n) :
    LinearSys.VerifyZono 𝕋 n :=
  let cm := LinearSys.step_verifyMidFloat cen
  let gm := cols.map LinearSys.step_verifyMidFloat
  ⟨cm.1, gm.map Prod.fst ++ P, (Interval.point fun l => addUp (addUp (rad l) (cm.2 l))
    (gm.foldl (fun acc x => addUp acc (x.2 l)) zero)).materialise.sup⟩

/-- The image `C T` of a zonotope with a box, as CORA maps it: the center and the generators by
`C`, the box as the generators `C eᵢ rᵢ`; the half-widths of the products form the new box. -/
@[step_of LinearSys.verifyZonoStepFloat]
def LinearSys.step_verifyZonoMapFloat (C : Mat 𝕋 q n) (T : LinearSys.VerifyZono 𝕋 n) :
    LinearSys.VerifyZono 𝕋 q :=
  let cm := LinearSys.step_verifyMulVecFloat C T.c
  let gm := T.G.map (LinearSys.step_verifyMulVecFloat C)
  let bm := (List.finRange n).map fun i =>                               -- C eᵢ rᵢ
    LinearSys.step_verifyMulVecFloat C fun l => if l = i then T.r i else zero
  ⟨cm.1, (gm ++ bm).map Prod.fst, (Interval.point fun l =>
    addUp (cm.2 l) ((gm ++ bm).foldl (fun acc x => addUp acc (x.2 l)) zero)).materialise.sup⟩

/-- `max 0 (maxⱼ Σₖ |m_jk| s_k / s_j)`, every operation rounded up: `≥ ‖S⁻¹ M S‖`. -/
@[step_of LinearSys.verifyZonoStepFloat]
def LinearSys.step_verifyScaledNormFloat (s : Vec 𝕋 n) (M : Mat 𝕋 n n) : 𝕋 :=
  maximum zero (maximumOver fun j => sumUp fun k => divUp (mulUp (absolute (M j k)) (s k)) (s j))

/-- `|c| + Σⱼ |gⱼ|`, rounded up: the magnitude of the carried zonotope. -/
@[step_of LinearSys.verifyZonoStepFloat]
def LinearSys.step_verifyZonoMagFloat (st : LinearSys.VerifyZonoState 𝕋 n m) : Vec 𝕋 n :=
  (Interval.point fun l => addUp (absolute (st.c l))
    (sumUp fun j => absolute (st.G l j))).materialise.sup

/-- The zonotope carried to `t_{k+1}`, `⟨D c + w, D G⟩` with its scaled error, and `D Φ` with its
scaled error; the input's parts of the state are kept. -/
@[step_of LinearSys.verifyZonoStepFloat]
def LinearSys.step_verifyZonoCarryFloat (s : Vec 𝕋 n) (D : Mat 𝕋 n n) (r : 𝕋)
    (w : Interval (Mat 𝕋 n 1)) (st : LinearSys.VerifyZonoState 𝕋 n m) :
    LinearSys.VerifyZonoState 𝕋 n m :=
  let scaled := LinearSys.step_verifyScaledVecFloat s
  let norm := LinearSys.step_verifyScaledNormFloat s
  let nE := addUp (norm D) r                                             -- ≥ ‖e^{AΔt}‖
  let wm := LinearSys.step_verifyMidFloat ⟨fun l => w.inf l 0, fun l => w.sup l 0⟩
  let Dc := Interval.matMul (Interval.point D) (Interval.point fun l (_ : Fin 1) => st.c l)
  let c' := (⟨fun l => addDown (Dc.inf l 0) (wm.1 l), fun l => addUp (Dc.sup l 0) (wm.1 l)⟩ :
    Interval (Vec 𝕋 n)).materialise
  let G' := (Interval.matMul (Interval.point D) (Interval.point st.G)).materialiseMat
  let gap := scaled fun l => addUp (addUp (subUp (c'.sup l) (c'.inf l))
    (sumUp fun j => subUp (G'.sup l j) (G'.inf l j))) (wm.2 l)
  let h' := addUp (addUp (mulUp nE st.h) (mulUp r (scaled (LinearSys.step_verifyZonoMagFloat st))))
    gap                                                                  -- the error at t_{k+1}
  let Φ' := (Interval.matMul (Interval.point D) (Interval.point st.Φ)).materialiseMat
  let φ' := addUp (addUp (mulUp nE st.φ) (mulUp r (norm st.Φ)))
    (norm fun j l => subUp (Φ'.sup j l) (Φ'.inf j l))
  { st with c := c'.sup, G := G'.sup, h := h', Φ := Φ'.sup, φ := φ' }

/-- The local errors of a carried step in the scales: `r ‖S⁻¹ z‖ + gap` of the zonotope and
`r ‖S⁻¹ Φ S‖ + width` of `Φ`, the terms of `step_verifyZonoCarryFloat` that do not carry. -/
@[step_of LinearSys.verifyZonoStepFloat]
def LinearSys.step_verifyZonoLocalFloat (s : Vec 𝕋 n) (D : Mat 𝕋 n n) (r : 𝕋)
    (w : Interval (Mat 𝕋 n 1)) (st : LinearSys.VerifyZonoState 𝕋 n m) : 𝕋 × 𝕋 :=
  let scaled := LinearSys.step_verifyScaledVecFloat s
  let norm := LinearSys.step_verifyScaledNormFloat s
  let wm := LinearSys.step_verifyMidFloat ⟨fun l => w.inf l 0, fun l => w.sup l 0⟩
  let Dc := Interval.matMul (Interval.point D) (Interval.point fun l (_ : Fin 1) => st.c l)
  let c' := (⟨fun l => addDown (Dc.inf l 0) (wm.1 l), fun l => addUp (Dc.sup l 0) (wm.1 l)⟩ :
    Interval (Vec 𝕋 n)).materialise
  let G' := (Interval.matMul (Interval.point D) (Interval.point st.G)).materialiseMat
  let gap := scaled fun l => addUp (addUp (subUp (c'.sup l) (c'.inf l))
    (sumUp fun j => subUp (G'.sup l j) (G'.inf l j))) (wm.2 l)
  let Φ' := (Interval.matMul (Interval.point D) (Interval.point st.Φ)).materialiseMat
  (addUp (mulUp r (scaled (LinearSys.step_verifyZonoMagFloat st))) gap,       -- the zonotope's
    addUp (mulUp r (norm st.Φ)) (norm fun j l => subUp (Φ'.sup j l) (Φ'.inf j l)))  -- `Φ`'s

/-- The errors carried in the Lyapunov weight `c` of `A` from `st` to `st'` over `Δt`: `β' = e^{μΔt}
β + √b √n max s · loc` (the same for `ψ`), back in the scales by `1/(√a min s)`; `h` and `φ` the
smaller of these and the Gershgorin carry (`Krylov.carryMinFloat`). -/
@[step_of LinearSys.verifyZonoStepFloat]
def LinearSys.step_verifyZonoWeightFloat (c : Krylov.LyapunovCertificateFloat 𝕋) (s : Vec 𝕋 n)
    (Δt : 𝕋) (loc : 𝕋 × 𝕋) (st st' : LinearSys.VerifyZonoState 𝕋 n m) :
    LinearSys.VerifyZonoState 𝕋 n m :=
  let g := expUp 30 (mulUp c.rate Δt)                                     -- ≥ e^{μΔt}
  let kn := mulUp (mulUp (sqrtUp 30 c.upper) (sqrtUp 30 (nsmulUp n one)))  -- ≥ √b √n max s
    (maximumOver s)
  let back := mulUp (sqrtUp 30 (divUp one c.lower))                       -- ≥ 1/(√a min s)
    (maximumOver fun i => divUp one (s i))
  let β' := addUp (mulUp g st.β) (mulUp kn loc.1)
  let ψ' := addUp (mulUp g st.ψ) (mulUp kn loc.2)
  let hL := Krylov.carryMinFloat st'.h (mulUp β' back)
  let φL := Krylov.carryMinFloat st'.φ (mulUp ψ' back)
  { st' with h := hL, φ := φL, β := β', ψ := ψ' }

/-- The state at `t_{k+1}` with an accepted weight's carry, if any: none if `μΔt` leaves the range
of the exponential. -/
@[step_of LinearSys.verifyZonoStepFloat]
def LinearSys.step_verifyZonoWeightedFloat (cert : Option (Krylov.LyapunovCertificateFloat 𝕋))
    (s : Vec 𝕋 n) (Δt : 𝕋) (D : Mat 𝕋 n n) (r : 𝕋) (w : Interval (Mat 𝕋 n 1))
    (st st₁ : LinearSys.VerifyZonoState 𝕋 n m) : Option (LinearSys.VerifyZonoState 𝕋 n m) :=
  match cert.filter fun c => c.ok with
  | none => some st₁
  | some c => if le (mulUp c.rate Δt) ((fun x => addDown x x)^[29] one) then
      some (LinearSys.step_verifyZonoWeightFloat c s Δt
        (LinearSys.step_verifyZonoLocalFloat s D r w st) st st₁)
    else none

/-- The orders of the input's solution carried by `Φ`: the first order's columns as generators,
its widths and the later orders' magnitudes as a box. -/
@[step_of LinearSys.verifyZonoStepFloat]
def LinearSys.step_verifyZonoOrdersFloat (Φ : Mat 𝕋 n n) (V : List (Interval (Mat 𝕋 n p))) :
    List (Vec 𝕋 n) × Vec 𝕋 n :=
  match V.map fun X => (Interval.matMul (Interval.point Φ) X).materialiseMat with
  | [] => ([], fun _ => zero)
  | X :: rest =>
    (List.ofFn fun j : Fin p => (Interval.point fun l => X.sup l j).materialise.sup,
      (Interval.point fun l => addUp (sumUp fun j => subUp (X.sup l j) (X.inf l j))
        (rest.foldl (fun acc X => addUp acc (sumUp fun j => X.magnitudeMat l j)) zero)
        ).materialise.sup)

/-- The varying input over the step carried by `Φ ≈ e^{A t_k}`: the orders, the remainder into
the box, the error `φ βU`; then CORA's reduction. -/
@[step_of LinearSys.verifyZonoStepFloat]
def LinearSys.step_verifyZonoInputStepFloat (s : Vec 𝕋 n) (I : LinearSys.VerifyInputSolution 𝕋 n p)
    (budget : 𝕋) (st : LinearSys.VerifyZonoState 𝕋 n m) : List (Vec 𝕋 n) × Vec 𝕋 n × 𝕋 :=
  let ord := LinearSys.step_verifyZonoOrdersFloat st.Φ I.V
  let box := (Interval.point fun l => addUp (addUp (st.b l) (ord.2 l))
    (sumUp fun j => mulUp (absolute (st.Φ l j)) (I.ρ j))).materialise.sup  -- the remainder
  let βU := LinearSys.step_verifyScaledVecFloat s fun l => addUp (I.V.foldl (fun acc X =>
    addUp acc (sumUp fun j => X.magnitudeMat l j)) zero) (I.ρ l)        -- ≥ ‖S⁻¹ PU(Δt)‖
  let red := LinearSys.verifyGirardReduceFloat st.P ord.1 box budget
  (red.1, red.2, addUp st.ρ (mulUp st.φ βU))

/-- The center of an interval matrix and its radius about it. -/
@[step_of LinearSys.verifyZonoStepFloat]
def LinearSys.step_verifyMatMidFloat (F : Interval (Mat 𝕋 n n)) : Mat 𝕋 n n × Mat 𝕋 n n :=
  let Fc := (Interval.point fun j l =>
    addUp (F.inf j l) (halfUp (subUp (F.sup j l) (F.inf j l)))).materialiseMat.sup
  (Fc, (Interval.point fun j l =>
    maximum (subUp (F.sup j l) (Fc j l)) (subUp (Fc j l) (F.inf j l))).materialiseMat.sup)

/-- The curvature `F_τ ⟨c, G⟩ + G_τ u₀` of a step from the state's matrices: the boxes `F_c c` and
`[G] u₀` of its center, the box `F_c G` of its generators, and the radius `F_r |⟨c, G⟩|`. -/
@[step_of LinearSys.verifyZonoStepFloat]
def LinearSys.step_verifyCurvatureFloat (F : Interval (Mat 𝕋 n n)) (gu : Interval (Mat 𝕋 n 1))
    (st : LinearSys.VerifyZonoState 𝕋 n m) : LinearSys.VerifyZonoCurvature 𝕋 n m :=
  let M := LinearSys.step_verifyMatMidFloat F
  ⟨Interval.matMul (Interval.point M.1) (Interval.point fun l (_ : Fin 1) => st.c l), gu,
    (Interval.matMul (Interval.point M.1) (Interval.point st.G)).materialiseMat,
    (Interval.point (mulVecUp M.2 (LinearSys.step_verifyZonoMagFloat st))).materialise.sup⟩

/-- The same curvature as `G_τ (A ⟨c, G⟩ + u₀)`, `F_τ = G_τ A`: that of the speed `⟨v, V⟩` under
`[G]`, plus `(|G_c| + G_r) dev` for the bound `dev` of the speed's rounding and of the width of
`u₀`. The two terms cancel in `v`, so the bound shrinks where the flow slows. -/
@[step_of LinearSys.verifyZonoStepFloat]
def LinearSys.step_verifySpeedCurvatureFloat (S : LinearSys.VerifyZonoSpeed 𝕋 n)
    (st : LinearSys.VerifyZonoState 𝕋 n m) : LinearSys.VerifyZonoCurvature 𝕋 n m :=
  let Ac := Interval.matMul (Interval.point S.A) (Interval.point fun l (_ : Fin 1) => st.c l)
  let v := LinearSys.step_verifyMidFloat                                 -- A c + u₀
    ⟨fun l => addDown (Ac.inf l 0) (S.u₀.inf l 0), fun l => addUp (Ac.sup l 0) (S.u₀.sup l 0)⟩
  let V := (Interval.matMul (Interval.point S.A) (Interval.point st.G)).materialiseMat  -- A G
  let dev := (Interval.point fun l =>
    addUp (v.2 l) (sumUp fun j => subUp (V.sup l j) (V.inf l j))).materialise.sup
  let K := LinearSys.step_verifyCurvatureFloat S.G (Interval.point fun _ _ => zero)
    { st with c := v.1, G := V.sup }
  let M := LinearSys.step_verifyMatMidFloat S.G
  { K with wr := (Interval.point fun l => addUp (K.wr l)
      (sumUp fun k => mulUp (addUp (absolute (M.1 l k)) (M.2 l k)) (dev k))).materialise.sup }

/-- The time-interval set over `[t_k, t_{k+1}]` in the state space, from the states `st` at `t_k`
and `st'` at `t_{k+1}`: CORA's `linComb` of the two zonotopes, the curvature `K` as boxes, the
input's generators and box at `t_{k+1}`, and the scaled error `h' + γ h + ρ'`. -/
@[step_of LinearSys.verifyZonoStepFloat]
def LinearSys.step_verifyZonoIntervalFloat (s : Vec 𝕋 n) (F : Interval (Mat 𝕋 n n))
    (K : LinearSys.VerifyZonoCurvature 𝕋 n m) (st st' : LinearSys.VerifyZonoState 𝕋 n m) :
    LinearSys.VerifyZono 𝕋 n :=
  let M := LinearSys.step_verifyMatMidFloat F
  let γ := addUp one (LinearSys.step_verifyScaledNormFloat s fun j l =>  -- ≥ ‖(1−λ)I + F_τ‖
    addUp (absolute (M.1 j l)) (M.2 j l))
  let e := addUp (addUp st'.h (mulUp γ st.h)) st'.ρ                     -- the scaled error
  let cen : Interval (Vec 𝕋 n) :=                                        -- (c + c')/2 + F_c c + G u
    ⟨fun l => addDown (addDown (halfDown (addDown (st.c l) (st'.c l))) (K.wc.inf l 0))
        (K.gu.inf l 0),
      fun l => addUp (addUp (halfUp (addUp (st.c l) (st'.c l))) (K.wc.sup l 0)) (K.gu.sup l 0)⟩
  let cols : List (Interval (Vec 𝕋 n)) :=                                -- CORA's linComb
    List.ofFn (fun j : Fin m => ⟨fun l => halfDown (addDown (st.G l j) (st'.G l j)),
      fun l => halfUp (addUp (st.G l j) (st'.G l j))⟩) ++
    List.ofFn (fun j : Fin m => ⟨fun l => halfDown (subDown (st.G l j) (st'.G l j)),
      fun l => halfUp (subUp (st.G l j) (st'.G l j))⟩) ++
    [⟨fun l => halfDown (subDown (st.c l) (st'.c l)), fun l => halfUp (subUp (st.c l) (st'.c l))⟩]
  let rad := fun l => addUp (addUp (addUp (st'.b l) (sumUp fun j => K.WG.magnitudeMat l j))
    (K.wr l)) (mulUp (s l) e)
  LinearSys.step_verifyZonoOfBoxesFloat cen cols st'.P rad

/-- The zonotope at the end of the step: the carried `⟨c', G'⟩`, the input's generators, and as a
box the input's box and the scaled errors `h' + ρ'`. -/
@[step_of LinearSys.verifyZonoStepFloat]
def LinearSys.step_verifyZonoStopFloat (s : Vec 𝕋 n) (st : LinearSys.VerifyZonoState 𝕋 n m) :
    LinearSys.VerifyZono 𝕋 n :=
  ⟨st.c, List.ofFn (fun j : Fin m => fun l => st.G l j) ++ st.P, (Interval.point fun l =>
    addUp (st.b l) (mulUp (s l) (addUp st.h st.ρ))).materialise.sup⟩

/-- What the varying input adds over the step at `t_k`: the first order's generators `Φ V₀`, and
the row sums of the later orders and of the remainder. -/
@[step_of LinearSys.verifyZonoStepFloat]
def LinearSys.step_verifyZonoShareFloat (Φ : Mat 𝕋 n n) (I : LinearSys.VerifyInputSolution 𝕋 n p) :
    List (Vec 𝕋 n) × Vec 𝕋 n :=
  let ord := LinearSys.step_verifyZonoOrdersFloat Φ I.V
  (ord.1, (Interval.point fun l => addUp (ord.2 l)
    (sumUp fun j => mulUp (absolute (Φ l j)) (I.ρ j))).materialise.sup)


-- =====================================  MAIN DEFINITION  ====================================== --

/-- One step: the varying input, the carried zonotope and `Φ`, the weight, then the sets. -/
def LinearSys.verifyZonoStepFloat (s : Vec 𝕋 n) (C : Mat 𝕋 q n)
    (cert : Option (Krylov.LyapunovCertificateFloat 𝕋)) (full : Bool) (budget : 𝕋)
    (L : LinearSys.VerifyZonoLevel 𝕋 n p) (st : LinearSys.VerifyZonoState 𝕋 n m) :
    Option (LinearSys.VerifyZonoStep 𝕋 n m q) :=
  let inp := LinearSys.step_verifyZonoInputStepFloat s L.I budget st     -- the varying input
  let st₁ := { LinearSys.step_verifyZonoCarryFloat s L.D L.r L.I.w st with
    P := inp.1, b := inp.2.1, ρ := inp.2.2 }
  match LinearSys.step_verifyZonoWeightedFloat cert s L.Δt L.D L.r L.I.w st st₁ with  -- the weight
  | none => none
  | some st' =>
    let share := LinearSys.step_verifyZonoShareFloat st.Φ L.I
    let Ze := LinearSys.step_verifyZonoStopFloat s st'                   -- at the end of the step
    if !full then some ⟨st', share, Ze, none⟩ else
    let K := match L.speed with                                          -- the curvature
      | none => LinearSys.step_verifyCurvatureFloat L.F L.gu st
      | some S => LinearSys.step_verifySpeedCurvatureFloat S st
    let Z := LinearSys.step_verifyZonoIntervalFloat s L.F K st st'       -- over the step
    some ⟨st', share, Ze, some (Z, LinearSys.step_verifyZonoMapFloat C Z,
      LinearSys.step_verifyZonoMapFloat C Ze)⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
