module

public import CORALean.Global.LinProg.Certify.Operations.Certify
public import CORALean.Global.Float.WithinTolMul

@[expose] public section

/-!
# Whether a row holds at every point of a program, proved

The largest value of `aᵀx` over the program is bounded with a certificate (`LinProg.certify` at the
cost `-a`): the row `aᵀx ≤ b` follows if the bound does not exceed `b`, or the program is proved
empty. With a positive tolerance the bound may also agree with `b` up to it (`withinTolMul`).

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
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]

namespace LinProg


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Whether the certified bound of the row does not exceed its offset. -/
def rowFollows (lp : LinProg 𝕋) (tol : 𝕋) (a : Array 𝕋) (b : 𝕋) : Bool :=
  -- the maximum of `aᵀx` is the negated minimum of `-aᵀx`
  match lp.certify [a.map neg] with
  | .ok [q] => q.2.empty || q.2.lower.any fun v =>
      le (neg v) b || (ltStrict zero tol && withinTolMul tol (neg v) b)
  | _ => false

end LinProg

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
