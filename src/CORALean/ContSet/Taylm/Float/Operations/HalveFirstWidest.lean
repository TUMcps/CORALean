module

public import CORALean.ContSet.Taylm.Float.Operations.HalveBox
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `Taylm.halveFirstWidest`

A piece of the search, a box with the bounds on it, replaced by the halves of the box across its
widest variable, the first of equally wide ones, each with its own bounds: CORA's `aux_halve`.

## Inputs
* `bnd` – the bounds on a box
* `p` – the piece

## Output
* the lower and the upper half; the piece itself without variables
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The widest variable of a box, the first of equally wide ones. -/
@[step_of Taylm.halveFirstWidest]
def Taylm.step_firstWidest (B : Fin n → Interval 𝕋) : Option (Fin n) :=
  (List.finRange n).foldl (fun best k => match best with
    | none => some k
    | some j =>
      if le (subUp (B k).sup (B k).inf) (subUp (B j).sup (B j).inf) then some j else some k) none


-- =====================================  MAIN DEFINITION  ====================================== --

def Taylm.halveFirstWidest (bnd : (Fin n → Interval 𝕋) → Interval 𝕋)
    (p : (Fin n → Interval 𝕋) × Interval 𝕋) : List ((Fin n → Interval 𝕋) × Interval 𝕋) :=
  match Taylm.step_firstWidest p.1 with
  | none => [p]
  | some β =>
    -- the halves as arrays, since the bounds read them again
    let a := Vector.ofFn (Taylm.halveBox p.1 β).1
    let b := Vector.ofFn (Taylm.halveBox p.1 β).2
    [fun k => a[k.val], fun k => b[k.val]].map fun B => (B, bnd B)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
