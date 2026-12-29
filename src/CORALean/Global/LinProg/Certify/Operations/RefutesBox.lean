module

public import CORALean.Global.Float.Interfaces
public import CORALean.Global.LinProg.HalfspaceCompact
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Rat.Lemmas

@[expose] public section

/-!
# Whether every point of a box violates a specification

The specification is a set by its rows, to stay out of or to stay in, and the box holds the output
of a run; its ends are rational, so that a run known exactly is a box of one point. In an unsafe set
every row holds on the whole box, out of a safe set one row fails on all of it, decided exactly.

## Inputs
* `H` – the rows of the set
* `isUnsafe` – whether the set is to be avoided, else it is the safe one
* `lo` – the lower ends of the box
* `hi` – the upper ends of the box

## Output
* whether every point of the box violates the specification
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The least value of a row over the box. -/
@[step_of HalfspaceRows.refutesBox]
def HalfspaceRows.step_lower (a : Array 𝕋) (lo hi : Fin n → ℚ) : ℚ :=
  ∑ j : Fin n, min (ToRat.toRat (a.getD j zero) * lo j)
    (ToRat.toRat (a.getD j zero) * hi j)

/-- The largest value of a row over the box. -/
@[step_of HalfspaceRows.refutesBox]
def HalfspaceRows.step_upper (a : Array 𝕋) (lo hi : Fin n → ℚ) : ℚ :=
  ∑ j : Fin n, max (ToRat.toRat (a.getD j zero) * lo j)
    (ToRat.toRat (a.getD j zero) * hi j)


-- =====================================  MAIN DEFINITION  ====================================== --

def HalfspaceRows.refutesBox (H : HalfspaceRows 𝕋) (isUnsafe : Bool) (lo hi : Fin n → ℚ) :
    Bool :=
  if isUnsafe then
    H.Ae.isEmpty && (List.range H.A.size).all fun i =>
      (step_upper (H.A.getD i #[]) lo hi ≤ ToRat.toRat (H.b.getD i zero) : Bool)
  else
    (List.range H.A.size).any (fun i =>
      (ToRat.toRat (H.b.getD i zero) < step_lower (H.A.getD i #[]) lo hi : Bool)) ||
    (List.range H.Ae.size).any fun i =>
      let b : ℚ := ToRat.toRat (H.be.getD i zero)
      let a := H.Ae.getD i #[]
      (b < step_lower a lo hi ∨ step_upper a lo hi < b : Bool)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
