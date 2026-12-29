module

public import CORALean.ContDynamics.NonlinearSys.Operations.DynExprAtoms

@[expose] public section

/-!
# Whether two expressions are certainly the same function, up to a tolerance

CORA.cpp's `same_function`: the two agree node by node, or they are the same
multiplied out (`DynExpr.terms`), the operations that are not multiplied out matched the same way;
where a product is too long, one operation on operands that are the same functions. Numbers agree
up to the tolerance `t`, absolutely or relatively; a missing term counts as zero.

## Inputs
* `n` – number of states
* `m` – number of inputs
* `t` – the tolerance
* `f` – the first expression
* `g` – the second expression

## Output
* `true` only if the two are the same function up to the tolerance
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- Whether two rational numbers differ by at most `t`, absolutely or relatively. -/
@[step_of DynExpr.sameFunction]
def DynExpr.step_near (t a b : ℚ) : Bool := |a - b| ≤ t || |a - b| ≤ t * min |a| |b|

/-- The number that a leaf is. -/
@[step_of DynExpr.sameFunction]
def DynExpr.step_number : DynExpr 𝕋 → Option ℚ
  | .zero => some 0
  | .one => some 1
  | .const c => some (ToRat.toRat c)
  | _ => none

/-- Whether two expressions agree node by node, their numbers up to `t`. -/
@[step_of DynExpr.sameFunction]
def DynExpr.step_sameTree (t : ℚ) : DynExpr 𝕋 → DynExpr 𝕋 → Bool
  | .x i, .x j | .u i, .u j => i == j
  | .add a b, .add c d | .sub a b, .sub c d | .mul a b, .mul c d
  | .div a b, .div c d => step_sameTree t a c && step_sameTree t b d
  | .neg a, .neg c | .sin a, .sin c | .cos a, .cos c | .exp a, .exp c | .sqrt a, .sqrt c
  | .log a, .log c | .tan a, .tan c | .atan a, .atan c => step_sameTree t a c
  | .pow a k, .pow c l => step_sameTree t a c && k == l
  | f, g => match step_number f, step_number g with
    | some a, some b => step_near t a b
    | _, _ => false

/-- The number of operations one below the other. -/
@[step_of DynExpr.sameFunction]
def DynExpr.step_depth : DynExpr 𝕋 → ℕ
  | .add a b | .sub a b | .mul a b | .div a b => max (step_depth a) (step_depth b) + 1
  | .neg a | .sin a | .cos a | .exp a | .sqrt a | .log a | .tan a | .atan a
  | .pow a _ => step_depth a + 1
  | _ => 1

/-- One operation on operands that agree by `r`. -/
@[step_of DynExpr.sameFunction]
def DynExpr.step_operands (r : DynExpr 𝕋 → DynExpr 𝕋 → Bool) : DynExpr 𝕋 → DynExpr 𝕋 → Bool
  | .add a b, .add c d | .sub a b, .sub c d | .mul a b, .mul c d
  | .div a b, .div c d => r a c && r b d
  | .neg a, .neg c | .sin a, .sin c | .cos a, .cos c | .exp a, .exp c | .sqrt a, .sqrt c
  | .log a, .log c | .tan a, .tan c | .atan a, .atan c => r a c
  | .pow a k, .pow c l => k == l && r a c
  | _, _ => false

/-- `b` beside the first operation without a partner that agrees with it by `r`; else beside
itself. -/
@[step_of DynExpr.sameFunction]
def DynExpr.step_place (r : DynExpr 𝕋 → DynExpr 𝕋 → Bool) (b : DynExpr 𝕋) :
    List (DynExpr 𝕋 × Option (DynExpr 𝕋)) → List (DynExpr 𝕋 × Option (DynExpr 𝕋))
  | [] => [(b, some b)]
  | p :: l => if p.2.isNone && r p.1 b then (p.1, some b) :: l else p :: step_place r b l

/-- The operations of two expressions, at one place those that agree by `r`; one that the other
side does not have stands on both. -/
@[step_of DynExpr.sameFunction]
def DynExpr.step_pairs (r : DynExpr 𝕋 → DynExpr 𝕋 → Bool) (A B : List (DynExpr 𝕋)) :
    List (DynExpr 𝕋 × DynExpr 𝕋) :=
  (B.foldl (fun l b => step_place r b l) (A.map fun a => (a, none))).map
    fun p => (p.1, p.2.getD p.1)

/-- The coefficient of the term with the exponents `e` of `N` variables, `0` for a missing one. -/
@[step_of DynExpr.sameFunction]
def DynExpr.step_coefficient (N : ℕ) (s : List (Array ℕ × ℚ)) (e : Array ℕ) : ℚ :=
  ((s.filter fun t => (List.finRange N).all fun i => t.1.getD i 0 == e.getD i 0).map (·.2)).sum

/-- Whether the coefficients of every term agree up to `t`. -/
@[step_of DynExpr.sameFunction]
def DynExpr.step_close (N : ℕ) (t : ℚ) (s l : List (Array ℕ × ℚ)) : Bool :=
  (s ++ l).all fun p => step_near t (step_coefficient N s p.1) (step_coefficient N l p.1)

/-- The comparison of expressions of at most `k` operations one below the other. -/
@[step_of DynExpr.sameFunction]
def DynExpr.step_compare (n m : ℕ) (t : ℚ) : ℕ → DynExpr 𝕋 → DynExpr 𝕋 → Bool
  | 0, _, _ => false
  | k + 1, f, g =>
    let r := step_compare n m t k
    f.step_sameTree t g ||
      if f.isAtom n m && g.isAtom n m then step_operands r f g else
      -- as polynomials in the matched operations
      let P := step_pairs r (f.atoms n m) (g.atoms n m)
      match f.terms n m (P.map (·.1)), g.terms n m (P.map (·.2)) with
      | some s, some l => step_close (n + m + P.length) t s l
      | _, _ => step_operands r f g


-- =====================================  MAIN DEFINITION  ====================================== --

def DynExpr.sameFunction (n m : ℕ) (t : ℚ) (f g : DynExpr 𝕋) : Bool :=
  step_compare n m t f.step_depth f g

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
