module

public import CORALean.ContSet.HPolytope.Float.HPolytope
public import CORALean.Global.Float.Interfaces

@[expose] public section

/-!
# `HPolytope.containsPoint`: whether a polytope holds a point, decided exactly

CORA.cpp's `Polytope::contains` of a point in halfspace form without a tolerance. The stored numbers
are decoded to ℚ (`ToRat`) and every row is decided there, slacks included, so both answers are
proofs: a point on the boundary is inside, one that misses a row by less than any tolerance is
outside. Only a polytope with an error box around it may stay undecided.

## Inputs
* `P` – H-polytope
* `x` – point of length `n`

## Output
* `true`: the point is in `P`; `false`: it is not; none: not decided (a row fails, but `P` has an
  error box)
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def HPolytope.containsPoint (P : HPolytope 𝕋 (Vec 𝕋 n)) (x : Vec 𝕋 n) : Option Bool :=
  let q : 𝕋 → ℚ := ToRat.toRat
  -- 1. every inequality `Aᵢ x ≤ bᵢ` up to its slack
  let ineqs := (List.finRange P.m).all fun i =>
    (∑ j, q (P.A i j) * q (x j) ≤ q (P.b i) + |q (P.b_error i)| : Bool)
  -- 2. every equality `Aeᵢ x = beᵢ` up to its slack
  let eqs := (List.finRange P.me).all fun i =>
    (|∑ j, q (P.Ae i j) * q (x j) - q (P.be i)| ≤ |q (P.be_error i)| : Bool)
  -- 3. whether the error box holds the origin, and whether it is the origin
  let around := (List.finRange n).all fun j =>
    (q (P.I_error.inf j) ≤ 0 ∧ 0 ≤ q (P.I_error.sup j) : Bool)
  let none_ := (List.finRange n).all fun j =>
    (q (P.I_error.inf j) = 0 ∧ q (P.I_error.sup j) = 0 : Bool)
  -- 4. the answer, where it is a proof
  if ineqs && eqs && around then some true else if none_ then some false else none

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
