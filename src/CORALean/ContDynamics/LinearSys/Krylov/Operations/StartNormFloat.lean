module

public import CORALean.Global.Float.Sqrt

@[expose] public section

/-!
# The scale of a start vector of the Arnoldi iteration, in floats

Line 1 of [1, Alg. 1] divides the start vector by its norm. The squares of a vector of entries
below `10⁻¹⁶²` underflow, so its norm is `0` in floats although the vector is not, and the quotient
is no number. Then the largest magnitude `m` is taken out first, `m ‖x / m‖₂`; for a vector of zeros
the scale is `1`. A norm that is not zero is returned as it is. The error bound of the subspace
holds for every scale (`Krylov.error_le_errorBoundFloat`), so the choice needs no proof.

## Inputs
* `p` – Newton steps per norm
* `x` – start vector

## Output
* the scale by which the start vector is divided

## References

* [1] [M. Althoff. "Reachability Analysis of Large Linear Systems with Uncertain Inputs in the
      Krylov Subspace". IEEE Transactions on Automatic Control,
      2020.](../../../../../../references/2020/althoff-tac-krylov.md)
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `‖x‖₂`, or `m ‖x / m‖₂` with `m = maxᵢ |xᵢ|` where that is not positive, or `1` for `x = 0`. -/
def Krylov.startNormFloat (p : ℕ) (x : Vec 𝕋 n) : 𝕋 :=
  let ν := normUp p x
  if le ν zero then
    let m := maximumOver fun i => absolute (x i)
    if le m zero then one else mulUp m (normUp p fun i => divUp (x i) m)
  else ν

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
