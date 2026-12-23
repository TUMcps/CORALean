module

public import CORALean.ContDynamics.LinearSys.Definitions.SubstepNode
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.Basic
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.ExpBallFloat
public import CORALean.ContSet.Interval.Float.Operations.MatMul
public import CORALean.ContSet.Interval.Float.Operations.MatPlus
public import CORALean.ContSet.Interval.Float.Operations.MaterialiseMat
public import CORALean.ContSet.Interval.Float.Operations.Point
public import CORALean.Global.Float.HalfPow
public import CORALean.Global.StepOf

@[expose] public section

/-!
# The matrices at the substeps of a step

`e^{A t}` and `∫₀ᵗ e^{As} ds` at the times `t = j h`, `j < 2ⁱ`, and at the end `2ⁱ h`, for the
substep `h = Δt / 2ᵏ`. The times double with `i`: those of the second half are those of the first
after the end so far, `e^{A(t+τ)} = e^{At} e^{Aτ}` and `∫₀^{t+τ} = ∫₀^τ + e^{Aτ} ∫₀ᵗ`. So every
matrix is a product of at most `k` factors, each a float matrix with a radius in the balanced norm:
the widths of interval matrix powers would grow like `e^{|A|t}`. `e^{A 2ⁱ h}` itself is
`MatExp.expBallFloat`.

## Inputs
* `A` – float system matrix
* `s` – positive float scales
* `Δt` – float step size
* `k` – number of halvings
* `E` – `e^{Ah}` with its radius
* `Γ` – `∫₀ʰ e^{As} ds` with its radius

## Output
* the nodes `j h`, `j < 2ⁱ`, and the node `2ⁱ h`; none if an exponential is not enclosed
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The product of two matrices with radii: the upper end of `X Y` and
`(‖X‖ + r) q + r ‖Y‖` plus the width of the rounding. -/
@[step_of LinearSys.substepNodesFloat]
def LinearSys.step_ballMul (s : Vec 𝕋 n) (X Y : Mat 𝕋 n n × 𝕋) : Mat 𝕋 n n × 𝕋 :=
  let Q := (Interval.matMul (Interval.point X.1) (Interval.point Y.1)).materialiseMat
  let w := MatExp.scaledNormUpFloat s fun j l => subUp (Q.sup j l) (Q.inf j l)
  (Q.sup, addUp (addUp (mulUp (addUp (MatExp.scaledNormUpFloat s X.1) X.2) Y.2)
    (mulUp X.2 (MatExp.scaledNormUpFloat s Y.1))) w)

/-- The sum of two matrices with radii. -/
@[step_of LinearSys.substepNodesFloat]
def LinearSys.step_ballAdd (s : Vec 𝕋 n) (X Y : Mat 𝕋 n n × 𝕋) : Mat 𝕋 n n × 𝕋 :=
  let Q := (Interval.matPlus (Interval.point X.1) (Interval.point Y.1)).materialiseMat
  let w := MatExp.scaledNormUpFloat s fun j l => subUp (Q.sup j l) (Q.inf j l)
  (Q.sup, addUp (addUp X.2 Y.2) w)

/-- The node at `t + τ` from those at `t` and `τ`. -/
@[step_of LinearSys.substepNodesFloat]
def LinearSys.step_substepShift (s : Vec 𝕋 n) (τ t : LinearSys.SubstepNode 𝕋 n) :
    LinearSys.SubstepNode 𝕋 n :=
  ⟨LinearSys.step_ballMul s t.E τ.E,
    LinearSys.step_ballAdd s τ.Γ (LinearSys.step_ballMul s τ.E t.Γ),
    (addDown t.θ.1 τ.θ.1, addUp t.θ.2 τ.θ.2)⟩


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The nodes `j h`, `j < 2ⁱ`, in order, and the node `2ⁱ h`. -/
def LinearSys.substepNodesFloat (A : Mat 𝕋 n n) (s : Vec 𝕋 n) (Δt : 𝕋) (k : ℕ)
    (E Γ : Mat 𝕋 n n × 𝕋) : ℕ → Option (List (LinearSys.SubstepNode 𝕋 n) ×
      LinearSys.SubstepNode 𝕋 n)
  | 0 => some ([⟨(fun i j => if i = j then one else zero, zero), (fun _ _ => zero, zero),
      (zero, zero)⟩], ⟨E, Γ, (halfPow k one, halfPow k one)⟩)
  | i + 1 => do
    let (T, τ) ← LinearSys.substepNodesFloat A s Δt k E Γ i
    let E' ← MatExp.expBallFloat A s (halfPow (k - (i + 1)) Δt)           -- e^{A 2ⁱ⁺¹ h}
    pure (T ++ T.map (LinearSys.step_substepShift s τ),
      { LinearSys.step_substepShift s τ τ with E := E' })

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
