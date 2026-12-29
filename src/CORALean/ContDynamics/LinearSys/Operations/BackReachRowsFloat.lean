module

public import CORALean.ContDynamics.LinearSys.Definitions.BackReachRows
public import CORALean.ContDynamics.LinearSys.Operations.SampledDistanceFloat
public import CORALean.ContSet.Interval.Float.Operations.Materialise
public import CORALean.ContSet.Interval.Float.Operations.MaterialiseMat
public import CORALean.ContSet.Interval.Float.Operations.MatMul

@[expose] public section

/-!
# The rows of a backward set after its steps, in floats

The states that no input keeps out of the target `C x ≤ d` after `N` steps, [1, Def. 6], from
outside: the halfspaces `C e^{A N Δt} x ≤ d - Σ ρ_U + Σ ρ_W`. The normals are the products of `C`
with a computed `M ≈ e^{AΔt}`; the proven distance of `M` and of a computed `T ≈ ∫₀^{Δt} e^{As} ds`
to the exact matrices (`sampledDistanceFloat`) bounds their error row by row. An input constant over
a step takes `ρ_U` off, rounded down; the disturbance gives back `ρ_W`, the larger of its values at
the ends of the step and the bend between them, rounded up.

## Inputs
* `A` – system matrix
* `M` – computed exponential of a step
* `T` – computed integral of the exponential over a step
* `Δt` – step size
* `N` – number of steps
* `C` – normals of the target
* `d` – offsets of the target
* `B` – input matrix
* `cu` – center of the input set
* `Gu` – generators of the input set, as columns
* `E` – disturbance matrix
* `cw` – center of the disturbance set
* `Gw` – generators of the disturbance set, as columns

## Output
* the rows, or none without a distance of the matrices

## References

* [1] [M. Wetzlinger and M. Althoff. "Backward Reachability Analysis of Perturbed Continuous-Time
      Linear Systems Using Set Propagation". IEEE Transactions on Automatic Control,
      2026.](../../../../../references/2026/wetzlinger-tac-backward-reachability.md)
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float CORALean.Float.FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n m p r q k : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The sum of the magnitudes of each row. -/
@[step_of LinearSys.backReachRowsFloat]
def LinearSys.step_rowNorm (M : Mat 𝕋 k n) : Vec 𝕋 k :=
  (Interval.point fun i => sumUp fun j => absolute (M i j)).materialise.inf

/-- The largest magnitude of the points of `c + G [-1, 1]`, mapped by `B`. -/
@[step_of LinearSys.backReachRowsFloat]
def LinearSys.step_setSize (B : Mat 𝕋 n m) (c : Vec 𝕋 m) (G : Mat 𝕋 m p) : 𝕋 :=
  mulUp (maximum zero (maximumOver (LinearSys.step_rowNorm B)))
    (maximum zero (maximumOver fun j =>
      addUp (absolute (c j)) (sumUp fun g => absolute (G j g))))

/-- `h²/8 a² e^{h a}` for `a = ‖A‖`, by `e^x ≤ (1 - x/256)^{-256}`; none if `h a ≥ 256`. -/
@[step_of LinearSys.backReachRowsFloat]
def LinearSys.step_bend (A : Mat 𝕋 n n) (Δt : 𝕋) : Option 𝕋 := do
  let x := mulUp Δt (maximum zero (maximumOver (LinearSys.step_rowNorm A)))
  let y := subDown one (half^[8] x)
  guard (ltStrict zero y = true)
  let e := (fun v => mulUp v v)^[8] (divUp one y)
  pure (half^[3] (mulUp (mulUp x x) e))

/-- What the input takes off each row, at least: the center of `V (c + G β)` and the magnitudes of
its generators, less `ζ` times the size of the set. -/
@[step_of LinearSys.backReachRowsFloat]
def LinearSys.step_inputGain (V : Interval (Mat 𝕋 k m)) (ζ : Vec 𝕋 k) (c : Vec 𝕋 m)
    (G : Mat 𝕋 m p) (size : 𝕋) : Vec 𝕋 k :=
  let c' := Interval.matMul V (Interval.point fun j (_ : Fin 1) => c j)
  let G' := (Interval.matMul V (Interval.point G)).materialiseMat
  fun i => subDown (addDown (c'.inf i 0) (sumDown fun g =>
    maximum zero (maximum (G'.inf i g) (neg (G'.sup i g))))) (mulUp (ζ i) size)

/-- The largest value of `-L (c + G β)` for the set of the disturbance, with the row error `η`. -/
@[step_of LinearSys.backReachRowsFloat]
def LinearSys.step_disturbanceSupport (L : Mat 𝕋 k n) (η : Vec 𝕋 k) (E : Mat 𝕋 n r) (c : Vec 𝕋 r)
    (G : Mat 𝕋 r q) (size : 𝕋) : Vec 𝕋 k :=
  let V := (Interval.matMul (Interval.point L) (Interval.point E)).materialiseMat
  let c' := Interval.matMul V (Interval.point fun j (_ : Fin 1) => c j)
  let G' := (Interval.matMul V (Interval.point G)).materialiseMat
  fun i => addUp (addUp (neg (c'.inf i 0)) (sumUp fun g =>
    maximum (absolute (G'.inf i g)) (absolute (G'.sup i g)))) (mulUp (η i) size)

/-- One step: the normals times `M`, their error, and the offsets less the input and more the
disturbance. `δ` bounds the 1-norm of a column of the errors of `M` and `T`, `γ` the bend. -/
@[step_of LinearSys.backReachRowsFloat]
def LinearSys.step_backReachNext (M T : Mat 𝕋 n n) (δ γ Δt : 𝕋) (B : Mat 𝕋 n m) (cu : Vec 𝕋 m)
    (Gu : Mat 𝕋 m p) (E : Mat 𝕋 n r) (cw : Vec 𝕋 r) (Gw : Mat 𝕋 r q)
    (s : LinearSys.BackReachRows 𝕋 k n) : LinearSys.BackReachRows 𝕋 k n :=
  let L := s.normal
  let ℓ := LinearSys.step_rowNorm L
  -- 1. the next normals and their error
  let P := (Interval.matMul (Interval.point L) (Interval.point M)).materialiseMat
  let grow := fun X : Mat 𝕋 n n => addUp (maximum zero (maximumOver (LinearSys.step_rowNorm X))) δ
  let gM := grow M
  let gT := grow T
  let η := (Interval.point fun i => addUp (addUp (sumUp fun j => subUp (P.sup i j) (P.inf i j))
    (mulUp (ℓ i) δ)) (mulUp (s.spread i) gM)).materialise.inf
  -- 2. the input
  let V := (Interval.matMul (Interval.matMul (Interval.point L)
    (Interval.point T)).materialiseMat (Interval.point B)).materialiseMat
  let ζ := fun i => addUp (mulUp (ℓ i) δ) (mulUp (s.spread i) gT)
  let ρ := LinearSys.step_inputGain V ζ cu Gu (LinearSys.step_setSize B cu Gu)
  -- 3. the disturbance at both ends of the step, and the bend
  let size := LinearSys.step_setSize E cw Gw
  let w₀ := LinearSys.step_disturbanceSupport L s.spread E cw Gw size
  let w₁ := LinearSys.step_disturbanceSupport P.inf η E cw Gw size
  let J := fun i => addUp (maximum (w₀ i) (w₁ i))
    (mulUp (mulUp γ (addUp (ℓ i) (s.spread i))) size)
  ⟨P.inf, η, (Interval.point fun i =>
    addUp (subUp (s.offset i) (ρ i)) (mulUp Δt (J i))).materialise.inf⟩


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The rows after `N` steps from the target. -/
def LinearSys.backReachRowsFloat (A M T : Mat 𝕋 n n) (Δt : 𝕋) (N : ℕ) (C : Mat 𝕋 k n)
    (d : Vec 𝕋 k) (B : Mat 𝕋 n m) (cu : Vec 𝕋 m) (Gu : Mat 𝕋 m p) (E : Mat 𝕋 n r) (cw : Vec 𝕋 r)
    (Gw : Mat 𝕋 r q) : Option (LinearSys.BackReachRows 𝕋 k n) := do
  -- 1. the matrices of a step
  let δ ← LinearSys.sampledDistanceFloat (q := n) A (diagonalBlock fun _ => one) Δt
    fun i => Fin.addCases (motive := fun _ => 𝕋) (M i) (T i)
  let γ ← LinearSys.step_bend A Δt
  -- 2. the steps from the target
  pure ((LinearSys.step_backReachNext M T (sumUp fun _ : Fin n => δ) γ Δt B cu Gu E cw Gw)^[N]
    ⟨C, fun _ => zero, d⟩)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
