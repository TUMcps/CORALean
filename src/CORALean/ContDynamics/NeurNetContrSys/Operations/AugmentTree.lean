module

public import CORALean.ContDynamics.NonlinearSys.Definitions.DynExpr
public import CORALean.Global.StepOf
public import Mathlib.Data.Nat.Notation

@[expose] public section

/-!
# The plant's trees on the augmented system of the closed loop

`augmentNonlin` on dynamics trees: the state `[x; a]` holds the plant's states and the network's
output, which the period keeps constant. A plant component reads the inputs `u_j`, `j < m`, from
the states `x_{n+j}` and the others from the external inputs `u_{j-m}`; the last `m` components
are zero. A state index past the plant's reads zero, as in the plant.

## Inputs
* `f` – trees of the plant's components
* `m` – number of the network's outputs

## Output
* trees of the augmented system's components
-/

-- Authors:       Claude Sonnet 5.5, Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

variable {𝕋 : Type} {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- A tree of the plant over the augmented state: the network's inputs are the states past `n`. -/
@[step_of NeurNetContrSys.augmentTree]
def step_augmentTree (n m : ℕ) : DynExpr 𝕋 → DynExpr 𝕋
  | .zero => .zero
  | .one => .one
  | .const c => .const c
  | .x i => if i < n then .x i else .zero
  | .u j => if j < m then .x (n + j) else .u (j - m)
  | .add a b => .add (step_augmentTree n m a) (step_augmentTree n m b)
  | .sub a b => .sub (step_augmentTree n m a) (step_augmentTree n m b)
  | .mul a b => .mul (step_augmentTree n m a) (step_augmentTree n m b)
  | .div a b => .div (step_augmentTree n m a) (step_augmentTree n m b)
  | .neg a => .neg (step_augmentTree n m a)
  | .sin a => .sin (step_augmentTree n m a)
  | .cos a => .cos (step_augmentTree n m a)
  | .exp a => .exp (step_augmentTree n m a)
  | .sqrt a => .sqrt (step_augmentTree n m a)
  | .log a => .log (step_augmentTree n m a)
  | .tan a => .tan (step_augmentTree n m a)
  | .atan a => .atan (step_augmentTree n m a)
  | .pow a k => .pow (step_augmentTree n m a) k


-- =====================================  MAIN DEFINITION  ====================================== --

def NeurNetContrSys.augmentTree (f : Fin n → DynExpr 𝕋) (m : ℕ) : Fin (n + m) → DynExpr 𝕋 :=
  fun i => if hi : i.val < n then step_augmentTree n m (f ⟨i.val, hi⟩) else .zero

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
