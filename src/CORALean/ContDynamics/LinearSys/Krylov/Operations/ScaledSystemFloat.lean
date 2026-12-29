module

public import CORALean.ContDynamics.LinearSys.Krylov.Operations.PowerOfTwoFloat
public import CORALean.Global.Float.SoundFloatArithmetic
public import CORALean.Global.StepOf

@[expose] public section

/-!
# The data of a linear system in the states `S⁻¹ x`, exactly or not at all

CORA.cpp's `priv_krylov_scale` moves the state matrix, the start vectors and the output rows to the
states `S⁻¹ x`, `S = diag(2^e)`, and only if every entry is exact. Here the entries are the products
with the powers of two, and exactness is decided by rounding both sides of the defining equation
both ways, so that no property of the format is used. At the round-to-nearest scalar and away from
the subnormal range the data is CORA.cpp's.

## Inputs
* `A` – the state matrix
* `V` – the start vectors, a row each
* `C` – the rows that meet the trajectories
* `e` – the exponents of `S`

## Output
* `S⁻¹ A S`, the rows `S⁻¹ v`, `C S` and the diagonal of `S`; `none` if an entry is not exact
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n k q : ℕ}

namespace Krylov


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- Whether `a b = c d` is certified: each product, rounded up, is at most the other rounded
down. -/
@[step_of scaledSystemFloat]
def step_sameProduct (a b c d : 𝕋) : Bool :=
  le (mulUp a b) (mulDown c d) && le (mulUp c d) (mulDown a b)


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The data of `ẋ = A x` with start vectors `V` and rows `C` in the states `S⁻¹ x`. -/
def scaledSystemFloat (A : Mat 𝕋 n n) (V : Mat 𝕋 k n) (C : Mat 𝕋 q n) (e : Fin n → ℤ) :
    Option (Mat 𝕋 n n × Mat 𝕋 k n × Mat 𝕋 q n × Vec 𝕋 n) :=
  let s : Vec 𝕋 n := fun i => powerOfTwoFloat (e i)
  let A' : Mat 𝕋 n n := fun i j => mulUp (A i j) (powerOfTwoFloat (e j - e i))
  let V' : Mat 𝕋 k n := fun v j => mulUp (V v j) (powerOfTwoFloat (-(e j)))
  let C' : Mat 𝕋 q n := fun r j => mulUp (C r j) (s j)
  -- `A' s_i = A s_j`, `V' s = V` and `C' = C s`
  let exactA := (List.finRange n).all fun i => (List.finRange n).all fun j =>
    step_sameProduct (A' i j) (s i) (A i j) (s j)
  let exactV := (List.finRange k).all fun v => (List.finRange n).all fun j =>
    step_sameProduct (V' v j) (s j) (V v j) one
  let exactC := (List.finRange q).all fun r => (List.finRange n).all fun j =>
    step_sameProduct (C' r j) one (C r j) (s j)
  if exactA && exactV && exactC then some (A', V', C', s) else none

end Krylov

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
