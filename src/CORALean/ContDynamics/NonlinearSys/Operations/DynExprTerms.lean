module

public import CORALean.ContDynamics.NonlinearSys.Definitions.DynExpr
public import CORALean.Global.Float.Interfaces
public import Mathlib.Data.Rat.Defs
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `DynExpr.terms`: a polynomial tree multiplied out

The terms of a tree of constants, variables, sums, differences, products, quotients by a constant
and powers up to 16, over the rationals: a coefficient beside one exponent per variable, every
monomial once and none with the coefficient zero. Two such trees are the same polynomial if and
only if their difference has no term.

## Inputs
* `n` – dimension
* `m` – number of inputs

## Output
* the terms, the states before the inputs; none for another tree, or for more than 4096 products of
  terms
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

/-- A term added to a list of terms. -/
@[step_of DynExpr.terms]
def DynExpr.step_insert (e : Array ℕ) (q : ℚ) : List (Array ℕ × ℚ) → List (Array ℕ × ℚ)
  | [] => if q = 0 then [] else [(e, q)]
  | t :: l =>
    if t.1 = e then if t.2 + q = 0 then l else (e, t.2 + q) :: l
    else t :: DynExpr.step_insert e q l

/-- The terms `s` times the monomial `e` and the number `q`, added to `l`. -/
@[step_of DynExpr.terms]
def DynExpr.step_addScaled (N : ℕ) (e : Array ℕ) (q : ℚ) (s l : List (Array ℕ × ℚ)) :
    List (Array ℕ × ℚ) :=
  s.foldl (fun l t =>
    step_insert (Array.ofFn fun i : Fin N => e.getD i 0 + t.1.getD i 0) (q * t.2) l) l

/-- The product of two lists of terms, unless it is too long. -/
@[step_of DynExpr.terms]
def DynExpr.step_mul (N : ℕ) (s l : List (Array ℕ × ℚ)) : Option (List (Array ℕ × ℚ)) :=
  if s.length * l.length ≤ 4096 then
    some (s.foldl (fun acc t => step_addScaled N t.1 t.2 l acc) [])
  else none

/-- The power `s ^ k`. -/
@[step_of DynExpr.terms]
def DynExpr.step_pow (N : ℕ) (s : List (Array ℕ × ℚ)) : ℕ → Option (List (Array ℕ × ℚ))
  | 0 => some (step_insert (Array.replicate N 0) 1 [])
  | k + 1 => (step_pow N s k).bind fun l => step_mul N s l

/-- The variable `i`. -/
@[step_of DynExpr.terms]
def DynExpr.step_var (N i : ℕ) : List (Array ℕ × ℚ) :=
  if i < N then [(Array.ofFn fun j : Fin N => if j.val = i then 1 else 0, 1)] else []

/-- The number that the terms are, if they have no variable. -/
@[step_of DynExpr.terms]
def DynExpr.step_constant (N : ℕ) : List (Array ℕ × ℚ) → Option ℚ
  | [t] => if t.1 = Array.replicate N 0 then some t.2 else none
  | _ => none


-- =====================================  MAIN DEFINITION  ====================================== --

def DynExpr.terms (n m : ℕ) : DynExpr 𝕋 → Option (List (Array ℕ × ℚ))
  | .zero => some []
  | .one => some (step_insert (Array.replicate (n + m) 0) 1 [])
  | .const c => some (step_insert (Array.replicate (n + m) 0) (ToRat.toRat c) [])
  | .x i => some (if i < n then step_var (n + m) i else [])
  | .u j => some (step_var (n + m) (n + j))
  | .neg a => (terms n m a).map fun s => step_addScaled (n + m) #[] (-1) s []
  | .add a b => (terms n m a).bind fun s =>
    (terms n m b).map fun t => step_addScaled (n + m) #[] 1 t s
  | .sub a b => (terms n m a).bind fun s =>
    (terms n m b).map fun t => step_addScaled (n + m) #[] (-1) t s
  | .mul a b => (terms n m a).bind fun s => (terms n m b).bind fun t => step_mul (n + m) s t
  -- a quotient by a constant only
  | .div a b => (terms n m a).bind fun s => (terms n m b).bind fun t =>
    (step_constant (n + m) t).map fun q => step_addScaled (n + m) #[] q⁻¹ s []
  | .pow a k => if 0 ≤ k ∧ k ≤ 16 then
      (terms n m a).bind fun s => step_pow (n + m) s k.toNat else none
  | _ => none

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
