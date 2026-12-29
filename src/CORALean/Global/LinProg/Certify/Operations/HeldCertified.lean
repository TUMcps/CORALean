module

public import CORALean.Global.LinProg.Certify.Operations.RepairFactors
public import CORALean.Global.StepOf

@[expose] public section

/-!
# A constrained zonotope held by another one, up to a tolerance

CORA.cpp returns an enclosure while its programs are checked only if this holds of the sets it was
computed around (unions, reductions, Minkowski differences). A linear program suggests an affine
map `y = β + Γ x` from the factors of `S` to those of `T`; it is moved onto the constraints of `T`
over the rationals. The rows of `M`, `N`, `P` and `Q` say how often a constraint of `S` is used.

## Inputs
* `S` – the set that is held
* `T` – the set that holds it
* `reach` – the tolerance, per coordinate
* `β` – the factors of `T` for the center of `S`
* `Γ` – the change of the factors of `T`, a list per factor of `S`
* `M` – the weights of the constraints of `S`, a row per coordinate
* `N` – the same, a row per constraint of `T`
* `P` – the same, a row per factor of `T`, for its upper bound
* `Q` – the same for its lower bound

## Output
* whether every point of `S` is proved to have a point of `T` within `reach`
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- Row `i` of `W` times column `l` of the constraint rows of `S`; at `none` times the offsets. -/
@[step_of ExactConZonotope.heldCertified]
def ExactConZonotope.step_weighted (S : ExactConZonotope) (W : Array (Array ℚ)) (i : ℕ)
    (l : Option ℕ) : ℚ :=
  ∑ k : Fin S.b.size, entry W i k * l.elim (S.b.getD k 0) (entry S.A k ·)

/-- Whether the map `β + Γ x` proves it: it meets the constraints of `T`, stays in the unit box, and
its points miss those of `S` by at most `reach`. -/
@[step_of ExactConZonotope.heldCertified]
def ExactConZonotope.step_embeds (S T : ExactConZonotope) (reach β : Array ℚ)
    (Γ M N P Q : Array (Array ℚ)) : Bool :=
  -- 1. the constraints of `T`: the constant part, then each factor of `S`
  ((List.range T.b.size).all fun r =>
    (∑ j : Fin T.m, entry T.A r j * β.getD j 0 = T.b.getD r 0 - S.step_weighted N r none : Bool) &&
      (List.finRange S.m).all fun l =>
        (∑ j : Fin T.m, entry T.A r j * entry Γ l j = S.step_weighted N r (some l) : Bool)) &&
  -- 2. the unit box: the factor `j` is at most one, and so is its negative
  ((List.finRange T.m).all fun j =>
    (β.getD j 0 + S.step_weighted P j none +
      ∑ l : Fin S.m, |entry Γ l j - S.step_weighted P j (some l)| ≤ 1 : Bool) &&
    (-β.getD j 0 + S.step_weighted Q j none +
      ∑ l : Fin S.m, |-entry Γ l j - S.step_weighted Q j (some l)| ≤ 1 : Bool)) &&
  -- 3. how far the points are apart
  (List.finRange T.n).all fun i =>
    (|T.c.getD i 0 + ∑ j : Fin T.m, entry T.G i j * β.getD j 0 - S.c.getD i 0 +
        S.step_weighted M i none| +
      ∑ l : Fin S.m, |∑ j : Fin T.m, entry T.G i j * entry Γ l j - entry S.G i l -
        S.step_weighted M i (some l)| ≤ reach.getD i 0 : Bool)


-- =====================================  MAIN DEFINITION  ====================================== --

def ExactConZonotope.heldCertified (S T : ExactConZonotope) (reach β : Array ℚ)
    (Γ M N P Q : Array (Array ℚ)) : Bool :=
  let rows := List.range T.b.size
  -- the map, moved onto the constraints of `T`; no entry is put on a face, one may exceed one
  let noise : ℚ := -2 ^ 20
  let β' := repairFactors T.A
    (rows.toArray.map fun r => T.b.getD r 0 - S.step_weighted N r none) noise β
  let Γ' := (List.range S.m).toArray.map fun l => repairFactors T.A
    (rows.toArray.map fun r => S.step_weighted N r (some l)) noise (Γ.getD l #[])
  S.step_embeds T reach β' Γ' M N P Q

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
