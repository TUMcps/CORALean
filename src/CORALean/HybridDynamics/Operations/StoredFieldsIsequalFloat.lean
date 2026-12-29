module

public import CORALean.HybridDynamics.Definitions.StoredAutomaton
public import CORALean.Global.Float.FloatOps
public import CORALean.Global.StepOf
public import Mathlib.Data.List.FinRange

@[expose] public section

/-!
# The matrices of two resets or flows compared

CORA.cpp's comparison of the matrices of a reset or a flow, field by field: both absent, or one
shape and every pair of numbers within the tolerance (`within_tol`), the difference computed from
above. Without a positive tolerance the numbers themselves are compared, which proves them equal
for every scalar.

## Inputs
* `tol` – tolerance, none unless positive
* `x` – the matrices of the first object
* `y` – the matrices of the second

## Output
* whether every matrix agrees
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   29-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- Whether two numbers agree up to the tolerance `tol`: absolutely, relative to the smaller
magnitude where there is one, or the same. The difference is taken both ways, so
that it is one from above. -/
@[step_of StoredFields.isequalFloat]
def StoredFields.step_within (tol a b : 𝕋) : Bool :=
  let abs := fun x : 𝕋 => maximum x (neg x)
  let d := maximum (addUp a (neg b)) (addUp b (neg a))
  let m := minimum (abs a) (abs b)
  le d tol || (ltStrict zero m && le (divUp d m) tol) || (le a b && le b a)

/-- Whether two numbers are the same. -/
@[step_of StoredFields.isequalFloat]
def StoredFields.step_same (a b : 𝕋) : Bool := le a b && le b a

/-- Both absent, or one shape and every pair of numbers passes the test `agree`. -/
@[step_of StoredFields.isequalFloat]
def StoredFields.step_sameField (agree : 𝕋 → 𝕋 → Bool) : Option (Σ r c : ℕ, Fin r → Fin c → 𝕋) →
    Option (Σ r c : ℕ, Fin r → Fin c → 𝕋) → Bool
  | none, none => true
  | some a, some b =>
    if h : b.1 = a.1 ∧ b.2.1 = a.2.1 then
      (List.finRange a.1).all fun i => (List.finRange a.2.1).all fun j =>
        agree (a.2.2 i j) (b.2.2 (Fin.cast h.1.symm i) (Fin.cast h.2.symm j))
    else false
  | _, _ => false


-- =====================================  MAIN DEFINITION  ====================================== --

def StoredFields.isequalFloat (tol : 𝕋) (x y : StoredFields 𝕋) : Bool :=
  let agree := if ltStrict zero tol then StoredFields.step_within tol else StoredFields.step_same
  x.length == y.length && (x.zip y).all fun p => StoredFields.step_sameField agree p.1 p.2

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
