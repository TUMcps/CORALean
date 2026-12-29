module

public import CORALean.Global.LinProg.Certify.Operations.Certify
public import CORALean.Global.LinProg.Certify.Operations.Basic
public import CORALean.Global.StepOf

@[expose] public section

/-!
# Whether a row holds at every point of a program, proved

The largest value of `aᵀx` over the program is bounded with a certificate (`LinProg.certify` at the
cost `-a`): the row `aᵀx ≤ b` follows if the bound does not exceed `b`, or the program is proved
empty. With a positive tolerance the bound may also exceed `b` by the tolerance in the units
of the row: its largest coefficient, or the offsets where they are larger.

## Inputs
* `lp` – the program
* `tol` – tolerance, none unless positive
* `a` – the coefficients of the row
* `b` – the offset of the row

## Output
* whether the row is proved to follow; `false` proves nothing
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   29-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]

namespace LinProg


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- Whether `v` exceeds `b` by a positive tolerance at most, relative to `size` or to the smaller
magnitude. -/
@[step_of rowFollows]
def step_nearOffset (tol : 𝕋) (size : ℚ) (v b : 𝕋) : Bool :=
  let (v, b) := (ToRat.toRat v, ToRat.toRat b)
  ltStrict zero tol && decide (v - b ≤ ToRat.toRat tol * max size (min |v| |b|))


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Whether the certified bound of the row does not exceed its offset. -/
def rowFollows (lp : LinProg 𝕋) (tol : 𝕋) (a : Array 𝕋) (b : 𝕋) : Bool :=
  -- the maximum of `aᵀx` is the negated minimum of `-aᵀx`
  match lp.certify [a.map neg] with
  | .ok [q] => q.2.empty || q.2.lower.any fun v =>
      le (neg v) b || step_nearOffset tol (rowSize lp.n a) (neg v) b
  | _ => false

end LinProg

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
