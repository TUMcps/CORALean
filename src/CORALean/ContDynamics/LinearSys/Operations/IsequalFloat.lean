module

public import CORALean.Global.Float.FloatOps
public import CORALean.Global.StepOf
public import Mathlib.Data.List.FinRange

@[expose] public section

/-!
# `isequal` of stored fields, generic in the scalar

The comparison of CORA.cpp's `LinearSys::isequal` and `LinearReset::isequal`: field by field, both
absent or both of one shape with every entry within `tol`, that is `|a - b| <= tol`, or
`|a - b| / min(|a|, |b|) <= tol`, or `a == b` (`within_tol`). At `ℝ` this is MATLAB's `withinTol`
of every entry (`isequalFloat_iff`).

## Inputs
* `tol` – tolerance
* `x` – fields of the first object
* `y` – fields of the second

## Output
* whether every field agrees
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- `within_tol` of one entry, the operations in C++'s order. -/
@[step_of LinearSys.isequalFloat]
def LinearSys.step_withinFloat (tol a b : 𝕋) : Bool :=
  let abs := fun x : 𝕋 => maximum x (neg x)
  -- the difference, and the smaller of the two magnitudes
  let d := abs (addUp a (neg b))
  let m := minimum (abs a) (abs b)
  -- absolutely, relatively where there is a magnitude to divide by, or equal
  le d tol || (!(le m zero) && le (divUp d m) tol) || (le a b && le b a)


/-- One field: both absent, or one shape and every entry within `tol`. -/
@[step_of LinearSys.isequalFloat]
def LinearSys.step_fieldFloat (tol : 𝕋) :
    Option (Σ r c : ℕ, Fin r → Fin c → 𝕋) → Option (Σ r c : ℕ, Fin r → Fin c → 𝕋) → Bool
  | none, none => true
  | some a, some b =>
    if h : b.1 = a.1 ∧ b.2.1 = a.2.1 then
      (List.finRange a.1).all fun i => (List.finRange a.2.1).all fun j =>
        LinearSys.step_withinFloat tol (a.2.2 i j)
          (b.2.2 (Fin.cast h.1.symm i) (Fin.cast h.2.symm j))
    else false
  | _, _ => false


-- =====================================  MAIN DEFINITION  ====================================== --

def LinearSys.isequalFloat (tol : 𝕋)
    (x y : List (Option (Σ r c : ℕ, Fin r → Fin c → 𝕋))) : Bool :=
  -- field by field
  (x.length == y.length) &&
    (x.zip y).all fun p => LinearSys.step_fieldFloat tol p.1 p.2

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
