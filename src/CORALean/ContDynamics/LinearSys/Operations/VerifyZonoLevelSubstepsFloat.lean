module

public import CORALean.ContDynamics.LinearSys.Definitions.VerifyZonoLevel
public import CORALean.ContDynamics.LinearSys.Operations.SubstepNodesFloat
public import CORALean.ContDynamics.LinearSys.Operations.VerifyInputSolutionFloat
public import CORALean.ContDynamics.LinearSys.Operations.VerifyZonoLevelFloat
public import CORALean.ContSet.Interval.Float.Operations.MagnitudeMat
public import CORALean.ContSet.Interval.Float.Operations.MatMul
public import CORALean.ContSet.Interval.Float.Operations.MatPlus
public import CORALean.ContSet.Interval.Float.Operations.MaterialiseMat
public import CORALean.ContSet.Interval.Float.Operations.Point
public import CORALean.ContSet.Interval.Float.Operations.Smul
public import CORALean.Global.Float.HalfPow
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `LinearSys.verifyZonoLevelSubstepsFloat`, the enclosures of a step size from substeps

`LinearSys.verifyZonoLevelFloat` sums its curvatures and the input's solution as series in `AΔt`,
which are not admissible for a large `‖AΔt‖`. Here they are composed from `N = 2ᵏ` substeps
`h = Δt / N`, `k` the least with balanced norm `‖Ah‖ ≤ 1`. With `θ = j / N` and `jh ≤ t ≤ (j+1)h`,
`e^{At} - 1 - (t/Δt)(e^{AΔt} - 1)` is between `D_j` and `D_{j+1}`, plus `e^{Ajh}` times the same of
the substep, `D_j = e^{Ajh} - (1-θ) - θ e^{AΔt}`; so is `∫₀ᵗ e^{As} ds` with
`K_j = ∫₀^{jh} - θ ∫₀^{Δt}`. The varying input is `Σ_j e^{Ajh}` times those of the substeps: the
mean `∫₀^{Δt} e^{As} ds M` as generators, what each substep differs from it as a box.

## Inputs
* `A` – float system matrix
* `s` – positive float scales
* `u₀` – float box of the constant input
* `MU` – float box of the generators of the input
* `Δt` – float step size
* `full` – whether the correction matrix of the state is computed
* `speed` – whether the curvature is bounded from the speed

## Output
* the enclosures of `Δt`; none if `‖AΔt‖` exceeds `2¹⁶` or an enclosure of `h` is not computed
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n p : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The box of a matrix with a radius in the balanced norm: `X ± r s_i / s_j`. -/
@[step_of LinearSys.verifyZonoLevelSubstepsFloat]
def LinearSys.step_ballBox (s : Vec 𝕋 n) (X : Mat 𝕋 n n × 𝕋) : Interval (Mat 𝕋 n n) :=
  let w := fun i j => mulUp X.2 (divUp (s i) (s j))
  (⟨fun i j => subDown (X.1 i j) (w i j), fun i j => addUp (X.1 i j) (w i j)⟩ :
    Interval (Mat 𝕋 n n)).materialiseMat

/-- `∫₀ʰ e^{As} ds` with a radius, by the input's solution of the generators `1`. -/
@[step_of LinearSys.verifyZonoLevelSubstepsFloat]
def LinearSys.step_substepIntegral (A : Mat 𝕋 n n) (s : Vec 𝕋 n) (h : 𝕋) :
    Option (Mat 𝕋 n n × 𝕋) :=
  (LinearSys.verifyInputSolutionFloat A s h (Interval.point fun _ (_ : Fin 1) => zero)
    (Interval.point fun i j => if i = j then one else zero) true).map fun I =>
      let X := (⟨fun i j => subDown (I.Vs.inf i j) (I.ρ i),
        fun i j => addUp (I.Vs.sup i j) (I.ρ i)⟩ :
        Interval (Mat 𝕋 n n)).materialiseMat
      (X.sup, MatExp.scaledNormUpFloat s fun i j => subUp (X.sup i j) (X.inf i j))

/-- The hull of `0` and the boxes. -/
@[step_of LinearSys.verifyZonoLevelSubstepsFloat]
def LinearSys.step_hullZero (Is : List (Interval (Mat 𝕋 n n))) : Interval (Mat 𝕋 n n) :=
  Is.foldl (fun acc I => (⟨fun i j => minimum (acc.inf i j) (I.inf i j),
    fun i j => maximum (acc.sup i j) (I.sup i j)⟩ : Interval (Mat 𝕋 n n)).materialiseMat)
    (Interval.point fun _ _ => zero)

/-- `X - θ Y` for the fraction `θ` of the node `N`. -/
@[step_of LinearSys.verifyZonoLevelSubstepsFloat]
def LinearSys.step_minusFraction (θ : 𝕋 × 𝕋) (X Y : Interval (Mat 𝕋 n p)) : Interval (Mat 𝕋 n p) :=
  Interval.matPlus X (Interval.smul (neg θ.2) (neg θ.1) Y)

/-- The curvatures of the step: the hull of the deviations of the nodes from the chord, plus the
hull of the substep's curvature carried to the nodes. -/
@[step_of LinearSys.verifyZonoLevelSubstepsFloat]
def LinearSys.step_substepCurvature (Fh : Interval (Mat 𝕋 n n))
    (Es Ds : List (Interval (Mat 𝕋 n n))) :
    Interval (Mat 𝕋 n n) :=
  (Interval.matPlus (LinearSys.step_hullZero Ds)
    (LinearSys.step_hullZero (Es.map fun E => Interval.matMul E Fh))).materialiseMat

/-- The varying input's share of the substep at a node past its mean: the row sums of
`|e^{Ajh} X₀ - Xm / N|` and of `|e^{Ajh}| r`. -/
@[step_of LinearSys.verifyZonoLevelSubstepsFloat]
def LinearSys.step_substepRest (E : Interval (Mat 𝕋 n n)) (X₀ Xc : Interval (Mat 𝕋 n p))
    (r : Vec 𝕋 n) (l : Fin n) : 𝕋 :=
  addUp (sumUp fun c => (Interval.matPlus (Interval.matMul E X₀) Xc).magnitudeMat l c)
    (sumUp fun m => mulUp (E.magnitudeMat l m) (r m))

/-- The input's boxes over the step from those of the substep `I`, the boxes `Es` of the nodes'
exponentials and `Γ` of the integral over the step. -/
@[step_of LinearSys.verifyZonoLevelSubstepsFloat]
def LinearSys.step_substepInput (k : ℕ) (I : LinearSys.VerifyInputSolution 𝕋 n p)
    (Es : List (Interval (Mat 𝕋 n n))) (Γ : Interval (Mat 𝕋 n n)) (u₀ : Interval (Mat 𝕋 n 1))
    (MU : Interval (Mat 𝕋 n p)) : LinearSys.VerifyInputSolution 𝕋 n p :=
  let X₀ := I.V.headD (Interval.point fun _ _ => zero)                   -- the first order at h
  let Xm := (Interval.matMul Γ MU).materialiseMat                         -- N times the mean
  let c := neg (halfPow k one)                                           -- -1 / N
  let Xc := (Interval.smul c c Xm).materialiseMat
  let r := (Interval.point fun l => I.V.tail.foldl                       -- the rest at h
    (fun acc X => addUp acc (sumUp fun j => X.magnitudeMat l j)) (I.ρ l)).materialise
  ⟨(Interval.matMul Γ u₀).materialiseMat, [Xm], Xm,
    (Es.foldl (fun acc E => (Interval.point fun l =>
      addUp (acc.sup l) (LinearSys.step_substepRest E X₀ Xc r.sup l)).materialise)
      (Interval.point fun _ => zero)).sup⟩


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The enclosures of `Δt` from those of `h = Δt / 2ᵏ`: the substep's own, the nodes, then the
exponential, the input and the curvatures over the step. -/
def LinearSys.verifyZonoLevelSubstepsFloat (A : Mat 𝕋 n n) (s : Vec 𝕋 n)
    (u₀ : Interval (Mat 𝕋 n 1)) (MU : Interval (Mat 𝕋 n p)) (Δt : 𝕋) (full speed : Bool) :
    Option (LinearSys.VerifyZonoLevel 𝕋 n p) := do
  -- 1. the substep `h` with balanced norm of `A h` at most 1, and its enclosures
  if !ltStrict zero Δt then none else
  let ν := mulUp (MatExp.scaledNormUpFloat s A) Δt
  let k ← (List.range' 1 16).find? fun k => le (halfPow k ν) one
  let h := halfPow k Δt
  let L ← LinearSys.verifyZonoLevelFloat A s u₀ MU h true true
  let S ← L.speed
  let Γh ← LinearSys.step_substepIntegral A s h
  -- 2. the matrices at the nodes `j h` and at the end, as boxes
  let D := (Interval.point L.D).materialiseMat.sup                       -- e^{Ah}, stored
  let (T, τ) ← LinearSys.substepNodesFloat A s Δt k (D, L.r) Γh k
  let Es := T.map fun N => LinearSys.step_ballBox s N.E
  let E := LinearSys.step_ballBox s τ.E
  let Γ := LinearSys.step_ballBox s τ.Γ
  -- 3. the curvatures `F` and `G`: `D_j` and `K_j` at the nodes, the substep's carried there
  let F := if full then LinearSys.step_substepCurvature L.F.materialiseMat Es (T.map fun N =>
      LinearSys.step_minusFraction N.θ (Interval.matPlus (LinearSys.step_ballBox s N.E)
        (Interval.smul (neg (subUp one N.θ.1)) (neg (subDown one N.θ.2))
          (Interval.point fun i j => if i = j then one else zero))) E)
    else Interval.point fun _ _ => zero
  let G := LinearSys.step_substepCurvature S.G.materialiseMat Es (T.map fun N =>
      LinearSys.step_minusFraction N.θ (LinearSys.step_ballBox s N.Γ) Γ)
  -- 4. the input over the step
  let I := LinearSys.step_substepInput k L.I Es Γ u₀ MU
  pure ⟨Δt, τ.E.1, τ.E.2, I, (Interval.matMul G u₀).materialiseMat, F,
    if full && speed then some ⟨A, u₀, G⟩ else none⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
