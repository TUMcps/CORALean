module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import CORALean.Global.StepOf
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Ring.Rat
public import Mathlib.Algebra.Order.Ring.Unbundled.Rat
public import Mathlib.Algebra.Order.Group.Abs

@[expose] public section

/-!
# `checkArxModel`: an input-output model against the state-space system it is derived from

CORA's `linearARX` writes `x⁺ = A x + B u`, `y = C x + D u` as `y(k) = ∑ Āᵢ y(k-i) + ∑ B̄ⱼ u(k-j)`
with `i` from 1 to `p` and `j` from 0 to `p`, by an observer or by Cayley-Hamilton. Both models give
the outputs of the system for every start state and input exactly if `C Aᵖ = ∑ Āᵢ C Aᵖ⁻ⁱ` and, for
every lag `j`, `Mⱼ = ∑_{i ≤ j} Āᵢ Mⱼ₋ᵢ + B̄ⱼ` with the Markov parameters `M₀ = D`,
`Mₗ = C Aˡ⁻¹ B`. The check asks both up to `tol` in every entry, exactly over ℚ.

## Inputs
* `tol` – tolerance
* `A` – state matrix
* `B` – input matrix
* `C` – output matrix
* `D` – feedthrough matrix
* `Abar` – coefficients of the outputs, `Abar i` of the lag `i + 1`
* `Bbar` – coefficients of the inputs, `Bbar j` of the lag `j`

## Output
* whether the model is accepted
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

variable {n m q p : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The Markov parameter of the lag `l`: `D`, or `C Aˡ⁻¹ B`. -/
@[step_of LinearSysDT.checkArxModel]
def LinearSysDT.step_markov (A : Matrix (Fin n) (Fin n) ℚ) (B : Matrix (Fin n) (Fin m) ℚ)
    (C : Matrix (Fin q) (Fin n) ℚ) (D : Matrix (Fin q) (Fin m) ℚ) : ℕ → Matrix (Fin q) (Fin m) ℚ
  | 0 => D
  | l + 1 => C * A ^ l * B


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Whether the model has the free response and the Markov parameters of the system, up to `tol`
in every entry. -/
def LinearSysDT.checkArxModel (tol : ℚ) (A : Matrix (Fin n) (Fin n) ℚ)
    (B : Matrix (Fin n) (Fin m) ℚ) (C : Matrix (Fin q) (Fin n) ℚ) (D : Matrix (Fin q) (Fin m) ℚ)
    (Abar : Fin p → Matrix (Fin q) (Fin q) ℚ) (Bbar : Fin (p + 1) → Matrix (Fin q) (Fin m) ℚ) :
    Bool :=
  -- 1. the free response
  let F := C * A ^ p - ∑ i : Fin p, Abar i * (C * A ^ (p - 1 - (i : ℕ)))
  -- 2. the response to the input of each lag
  let G : Fin (p + 1) → Matrix (Fin q) (Fin m) ℚ := fun j =>
    LinearSysDT.step_markov A B C D j - (∑ i : Fin p,
      if (i : ℕ) + 1 ≤ j then Abar i * LinearSysDT.step_markov A B C D (j - 1 - i) else 0) - Bbar j
  ((∀ o s, |F o s| ≤ tol) ∧ (∀ j o s, |G j o s| ≤ tol) : Bool)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
