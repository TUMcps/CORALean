module

public import CORALean.ContDynamics.NonlinearSys.Definitions.FloatThirdModel
public import CORALean.ContDynamics.NonlinearSys.Operations.DynExprThirdEncloseFloat
public import CORALean.ContDynamics.NonlinearSys.Operations.DynModelFloat

@[expose] public section

/-!
# The third-order model of a field given by trees

`dynModelFloat` with the boxes of the third derivatives: the ranges of `thirdEncloseFloat` for the
variables `a ≤ b ≤ c`, each computed once, read at every order of the three (the derivatives of a
smooth field commute). There are none if one of the trees is not smooth on the box.

## Inputs
* `p` – the order of the elementary functions' series
* `n` – number of states
* `m` – number of inputs
* `f` – the trees of the field

## Output
* the model with third derivatives
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The three variables in ascending order. -/
@[step_of NonlinearSys.dynModelThirdFloat]
def NonlinearSys.step_sort3 {d : ℕ} (a b c : Fin d) : Fin d × Fin d × Fin d :=
  (min a (min b c), max (min a b) (min (max a b) c), max a (max b c))

/-- The ranges of the third derivatives of the component `e`, one row of a row per variable; the
entries whose variables do not ascend are left empty. -/
@[step_of NonlinearSys.dynModelThirdFloat]
def NonlinearSys.step_thirdTable (p : ℕ) (X : Interval (Vec 𝕋 n)) (U : Interval (Vec 𝕋 m))
    (e : DynExpr 𝕋) :
    Vector (Vector (Vector (Option (Interval (Vec 𝕋 1))) (n + m)) (n + m)) (n + m) :=
  Vector.ofFn fun a => Vector.ofFn fun b => Vector.ofFn fun c =>
    if a ≤ b ∧ b ≤ c then e.thirdEncloseFloat p X U a b c else none

/-- Whether every ascending entry of a table has a range. -/
@[step_of NonlinearSys.dynModelThirdFloat]
def NonlinearSys.step_thirdOk {d : ℕ}
    (T : Vector (Vector (Vector (Option (Interval (Vec 𝕋 1))) d) d) d) : Bool :=
  (List.finRange d).all fun a => (List.finRange d).all fun b => (List.finRange d).all fun c =>
    !(decide (a ≤ b ∧ b ≤ c)) || (((T.get a).get b).get c).isSome

/-- The entry `(j, k, l)` of a table: the range at the ascending variables. -/
@[step_of NonlinearSys.dynModelThirdFloat]
def NonlinearSys.step_thirdEntry {d : ℕ}
    (T : Vector (Vector (Vector (Option (Interval (Vec 𝕋 1))) d) d) d) (j k l : Fin d) :
    Interval (Vec 𝕋 1) :=
  let s := NonlinearSys.step_sort3 j k l
  (((T.get s.1).get s.2.1).get s.2.2).getD (Interval.point fun _ => FloatOps.zero)


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The `FloatThirdModel` of the field `f`. -/
def NonlinearSys.dynModelThirdFloat (p n m : ℕ) (f : Fin n → DynExpr 𝕋) :
    NonlinearSys.FloatThirdModel 𝕋 n m :=
  let M := NonlinearSys.dynModelFloat p n m f
  { M with
    third := fun X U =>
      let X := X.materialise; let U := U.materialise
      -- 1. the tables, one per component
      let T := Vector.ofFn fun i => NonlinearSys.step_thirdTable p X U (f i)
      -- 2. the boxes, if every tree is smooth
      if M.dom X U && (List.finRange n).all fun i => NonlinearSys.step_thirdOk (T.get i) then
        some fun i j => ⟨fun k l => (NonlinearSys.step_thirdEntry (T.get i) j k l).inf 0,
          fun k l => (NonlinearSys.step_thirdEntry (T.get i) j k l).sup 0⟩
      else none }

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
