module

public import CORALean.ContDynamics.NonlinearSys.Operations.DynExprSame
public import CORALean.ContDynamics.NonlinearSys.Definitions.DynExpr
public import CORALean.Global.Float.Interfaces
public import Mathlib.Data.Rat.Defs
public import CORALean.Global.StepOf

@[expose] public section

/-!
# An expression multiplied out

The expression as a sum of terms with rational coefficients: a polynomial in the states, the inputs
and the operations of a list, `sin` of something for example. A quotient is multiplied out if its
divisor is a number, a power up to 16. As CORA.cpp's `aux_terms`.

## Inputs
* `n` – number of states
* `m` – number of inputs

## Output
* for the operations that count as variables, after the states and the inputs, and an expression:
  its terms, each the exponents of the variables and the coefficient; none for an operation that is
  not in the list, and where a product has more than 4096 pairs of terms
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   29-December-2026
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

/-- The variable of an operation that is not multiplied out: those of the list come after the states
and the inputs. -/
@[step_of DynExpr.terms]
def DynExpr.step_operation (n m : ℕ) (A : List (DynExpr 𝕋)) (f : DynExpr 𝕋) :
    Option (List (Array ℕ × ℚ)) :=
  (A.findIdx? fun a => a.same f).map fun k => step_var (n + m + A.length) (n + m + k)

/-- The number that the terms are, if they have no variable. -/
@[step_of DynExpr.terms]
def DynExpr.step_constant (N : ℕ) : List (Array ℕ × ℚ) → Option ℚ
  | [t] => if t.1 = Array.replicate N 0 then some t.2 else none
  | _ => none


-- =====================================  MAIN DEFINITION  ====================================== --

def DynExpr.terms (n m : ℕ) : List (DynExpr 𝕋) → DynExpr 𝕋 → Option (List (Array ℕ × ℚ))
  | _, .zero => some []
  | A, .one => some (step_insert (Array.replicate (n + m + A.length) 0) 1 [])
  | A, .const c => some (step_insert (Array.replicate (n + m + A.length) 0) (ToRat.toRat c) [])
  | A, .x i => some (if i < n then step_var (n + m + A.length) i else [])
  | A, .u j => some (if j < m then step_var (n + m + A.length) (n + j) else [])
  | A, .neg a => (terms n m A a).map fun s => step_addScaled (n + m + A.length) #[] (-1) s []
  | A, .add a b => (terms n m A a).bind fun s =>
    (terms n m A b).map fun t => step_addScaled (n + m + A.length) #[] 1 t s
  | A, .sub a b => (terms n m A a).bind fun s =>
    (terms n m A b).map fun t => step_addScaled (n + m + A.length) #[] (-1) t s
  | A, .mul a b => (terms n m A a).bind fun s =>
    (terms n m A b).bind fun t => step_mul (n + m + A.length) s t
  -- a quotient by a number, a power up to 16
  | A, .div a b => match (terms n m [] b).bind (step_constant (n + m)) with
    | some q => (terms n m A a).map fun s => step_addScaled (n + m + A.length) #[] q⁻¹ s []
    | none => step_operation n m A (.div a b)
  | A, .pow a k => if 0 ≤ k ∧ k ≤ 16 then
      (terms n m A a).bind fun s => step_pow (n + m + A.length) s k.toNat
    else step_operation n m A (.pow a k)
  | A, f => step_operation n m A f

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
