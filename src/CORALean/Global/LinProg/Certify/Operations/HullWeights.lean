module

public import CORALean.Global.Float.Interfaces
public import CORALean.Global.LinProg.Certify.Operations.SolveQ
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# The weights of a convex combination, solved exactly on a support

CORA.cpp's `aux_weights_proved` (`priv_solver_programs.cpp`): the equalities `∑ λ_k v_k = x`,
`∑ λ_k = 1` solved over ℚ for the weights of the points in `support`, the others zero. The weights
are kept only if they hold: every one is nonnegative, they sum to one and they combine the points to
`x`, all decided exactly. The support is free, whoever proposed it.

## Inputs
* `points` – the points, one row each
* `x` – the point to combine
* `support` – the positions of the points that may have a weight

## Output
* the weights of the points in `support`, none if there are none or one is negative
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]

namespace LinProg


-- =====================================  MAIN DEFINITION  ====================================== --

def hullWeights (points : Array (Array 𝕋)) (x : Array 𝕋) (support : List ℕ) :
    Option (Array ℚ) :=
  -- entry i of the k-th point of the support
  let v := fun (k i : ℕ) => ToRat.toRat ((points.getD (support.getD k 0) #[]).getD i zero)
  let s := support.length
  -- 1. one row per coordinate, then the sum of the weights
  let M := ((List.range x.size).toArray.map fun i => (List.range s).toArray.map fun k => v k i).push
    (Array.replicate s 1)
  let t := (x.map ToRat.toRat).push 1
  -- 2. the weights, kept if they are a convex combination that is `x`
  (solveQ M t s).filter fun w =>
    support.all (fun k => (k < points.size : Bool)) &&
    (List.finRange s).all (fun k => (0 ≤ w.getD k 0 : Bool)) &&
    (∑ k : Fin s, w.getD k 0 = 1 : Bool) &&
    (List.finRange x.size).all fun i =>
      (∑ k : Fin s, w.getD k 0 * v k i = ToRat.toRat (x.getD i zero) : Bool)

end LinProg

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
