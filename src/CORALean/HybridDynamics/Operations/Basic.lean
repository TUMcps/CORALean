module

public import CORALean.HybridDynamics.Definitions.NonlinearReset
public import CORALean.HybridDynamics.Definitions.ResolveSource
public import CORALean.HybridDynamics.Definitions.Transition
public import CORALean.HybridDynamics.Operations.StoredLocationIsequalFloat
public import CORALean.ContSet.Conversion.Float.Operations.Zonotope_to_Interval
public import CORALean.ContSet.Interval.Float.Operations.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Real.Basic

@[expose] public section

/-!
# `HybridDynamics/Operations`: small declarations

One section per declaration, at most five code lines each; alphabetical, after the
sections each one uses (CONTRIBUTING, "Small declarations").
-/


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --


namespace CORALean

section
-- The number of globally bound inputs, CORA's `numGlobalInputs = nnz(idxGlobalInput)`.
variable {N g k : ℕ} {n m p : Fin k → ℕ}


-- ==================================  `HybridAutomaton.uloc`  ================================== --
-- Authors:       Claude Opus 5.5
-- Written:       12-October-2026
-- Last update:   ---
-- Reviewed:      ---

/-- Intended `uloc{l}`: `u` at every location below `numLoc`.

`uloc = repmat({params.u},numLoc,1)`: every location `l < numLoc` gets `u` itself. -/
def HybridAutomaton.uloc {α : Type} (numLoc : Nat) (u : α) (l : Nat) : Option α :=
  if l < numLoc then some u else none


end

section
open CORALean.Float Matrix

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ================================  `Location.joinedBoxFloat`  ================================= --
-- Authors:       Claude Sonnet 5.5
-- Written:       12-November-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The boxes of the zonotopes `R₀ :: Rs`, joined: a box that holds every state of each of them. -/
def Location.joinedBoxFloat (R₀ : Zonotope (Vec 𝕋 n)) (Rs : List (Zonotope (Vec 𝕋 n))) :
    Interval (Vec 𝕋 n) :=
  (Rs.map Zonotope.interval).foldl Interval.or R₀.interval

end

section
variable {N g k : ℕ} {n m p : Fin k → ℕ}


-- ==============================  `NonlinearReset.globalColumns`  ============================== --
-- Authors:       Claude Opus 5.5
-- Written:       04-October-2026
-- Last update:   ---
-- Reviewed:      ---

/-- CORA's `numGlobalInputs = nnz(idxGlobalInput)` in `nonlinearReset/resolve`: how many inputs of
the components are bound to a global input, counted with repetitions. -/
def NonlinearReset.globalColumns (inputBinds : ∀ i, Fin (m i) → ResolveSource k p g) : ℕ :=
  (Finset.univ.filter fun ij : (Σ i, Fin (m i)) =>
    ∃ a, inputBinds ij.1 ij.2 = .global a).card


-- ========================================  `scatter`  ========================================= --
-- Authors:       Claude Opus 5.5
-- Written:       04-October-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The entries of `v` placed at the coordinates `σ` of a larger vector, zero elsewhere: MATLAB's
`x(σ) = v` on a zero vector. `resolve` of a reset writes a block `B(stateBinds{i}, ...)`. -/
def scatter {n N : ℕ} (σ : Fin n → Fin N) (v : Fin n → ℝ) : Fin N → ℝ :=
  fun a => ∑ r, if σ r = a then v r else 0

end

section
open CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ============================  `StoredLocation.isequalListFloat`  ============================= --
-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- CORA.cpp's `HybridAutomaton::isequal`: as many locations, equal one by one in their order. -/
def StoredLocation.isequalListFloat (tol : 𝕋) (a b : List (StoredLocation 𝕋)) : Bool :=
  a.length == b.length && (a.zip b).all fun p => p.1.isequalFloat tol p.2


end

section
open Matrix Scalar
variable {G : ℕ → Type} {L 𝕋 : Type} [Scalar 𝕋] {n : ℕ}


-- ====================================  `Transition.reset`  ==================================== --
-- Authors:       Claude Sonnet 5
-- Written:       02-September-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The map the coefficients denote, which is what a run applies at a jump. -/
def Transition.reset (e : Transition G L 𝕋 n) (x : Vec ℝ n) : Vec ℝ n :=
  toRealMat e.W *ᵥ x + toRealVec e.w


-- ==============================  `Transition.toNonlinearReset`  =============================== --
-- Authors:       Claude Sonnet 5.5
-- Written:       02-October-2026
-- Last update:   ---
-- Reviewed:      ---

/-- A transition's affine reset `x ↦ W x + w` as a nonlinear reset, which ignores its input: CORA's
`linearReset` is a `nonlinearReset` with a function that happens to be affine. -/
def Transition.toNonlinearReset (e : Transition G L 𝕋 n) : NonlinearReset n 0 n where
  f := fun x _ => e.reset x

end

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
