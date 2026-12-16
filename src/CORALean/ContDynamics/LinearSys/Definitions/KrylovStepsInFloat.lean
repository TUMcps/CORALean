module

public import CORALean.ContSet.Zonotope.Float.Zonotope
public import CORALean.Global.Tensor

@[expose] public section

/-!
# What the steps of CORA.cpp's Krylov reach take from the other Krylov files, over floats

The data that `alg::Krylov` (`krylov.cpp`) takes from the Krylov subspaces, windows and inputs:
the output map `C`, `R0` and the input solution `RV`; per vector of `R0` (the center, then the
generators; none for a zero vector) its restart windows, each with `V`, `H`, the norm `|v|`, the
interval matrix `F` of its curvature, its error and its number of steps; the subspaces `V`, `H`,
`|v|` and error bounds of the vectors of `RV`; the constant input in its subspace; the time at the
end of every step. What the steps compute from it once, and the state of a vector and of the run
between the steps.
-/

-- Authors:       Claude Opus 5.5
-- Written:       16-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float


-- ========================================  MAIN TYPE  ========================================= --

/-- One restart window of a vector of `n` states: its subspace of order `k`. -/
structure LinearSys.KrylovWindowIn (𝕋 : Type) (n : ℕ) where
  k : ℕ
  V : Mat 𝕋 n k
  H : Mat 𝕋 k k
  norm : 𝕋
  /-- The correction matrix of the curvature at the step size. -/
  F : Interval (Mat 𝕋 k k)
  error : 𝕋
  steps : ℕ

/-- The subspace of a vector of the input solution, with the bound of its error. -/
structure LinearSys.KrylovSpaceIn (𝕋 : Type) (n : ℕ) where
  k : ℕ
  V : Mat 𝕋 n k
  H : Mat 𝕋 k k
  norm : 𝕋
  bound : 𝕋

/-- The constant input in its subspace of order `k`: `C V` and `H`, the state rows `V` of the basis,
the correction matrix `G(H)`, the bound of the error, and whether the input is not zero. -/
structure LinearSys.KrylovConstantIn (𝕋 : Type) (n p : ℕ) where
  k : ℕ
  proj : Mat 𝕋 p k
  H : Mat 𝕋 k k
  V : Mat 𝕋 n k
  G : Interval (Mat 𝕋 k k)
  bound : 𝕋
  active : Bool

/-- What the steps take from the other Krylov files. -/
structure LinearSys.KrylovStepsIn (𝕋 : Type) (n p : ℕ) where
  C : Mat 𝕋 p n
  R0 : Zonotope (Vec 𝕋 n)
  RV : Zonotope (Vec 𝕋 n)
  /-- The windows of each vector of `R0`, and the subspace of each vector of `RV`; none for zero. -/
  vectors : List (Option (List (LinearSys.KrylovWindowIn 𝕋 n)))
  inputSpaces : List (Option (LinearSys.KrylovSpaceIn 𝕋 n))
  constant : LinearSys.KrylovConstantIn 𝕋 n p
  /-- The time at the end of every step. -/
  times : List 𝕋

/-- A subspace mapped to the outputs: `|v| C V` and `H`. -/
structure LinearSys.KrylovProjected (𝕋 : Type) (p : ℕ) where
  k : ℕ
  proj : Mat 𝕋 p k
  H : Mat 𝕋 k k

/-- What the steps compute once: the subspaces of `RV` and of the constant input mapped to the
outputs, the error radii of both inputs, and `C RV`. -/
structure LinearSys.KrylovSetup (𝕋 : Type) (p : ℕ) where
  spaces : List (Option (LinearSys.KrylovProjected 𝕋 p))
  uSpace : LinearSys.KrylovProjected 𝕋 p
  errorRv : Vec 𝕋 p
  errorTrans : Vec 𝕋 p
  RVC : Zonotope (Vec 𝕋 p)

/-- The state of a vector of `R0`: its current window (order `k`) with `|v| C V`, `e^{H Δt}`, the
state `y`, the steps left, and the windows after it. -/
structure LinearSys.KrylovVectorState (𝕋 : Type) (n p : ℕ) where
  k : ℕ
  proj : Mat 𝕋 p k
  eHdt : Mat 𝕋 k k
  F : Interval (Mat 𝕋 k k)
  y : Vec 𝕋 k
  error : 𝕋
  left : ℕ
  rest : List (LinearSys.KrylovWindowIn 𝕋 n)

/-- The state of the run between steps: the vectors, the set at the start of the step, the input
boxes so far (none before the first step) and the sets so far. -/
structure LinearSys.KrylovRun (𝕋 : Type) (n p : ℕ) where
  states : List (Option (LinearSys.KrylovVectorState 𝕋 n p))
  previous : Zonotope (Vec 𝕋 p)
  U₀ : Option (Interval (Vec 𝕋 p))
  out : List (Zonotope (Vec 𝕋 p) × Zonotope (Vec 𝕋 p))

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
