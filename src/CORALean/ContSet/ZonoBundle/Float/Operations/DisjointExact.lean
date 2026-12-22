module

public import CORALean.ContSet.ZonoBundle.Float.ZonoBundle
public import CORALean.Global.LinProg.Certify.Operations.CertifyExact
public import CORALean.Global.LinProg.Certify.Operations.WithBoundRows
public import CORALean.Global.StepOf
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# `ZonoBundle.disjointExact`: a proof that the members of a bundle share no point

A point `x` of the bundle is, for every member `i`, `x = cᵢ + Gᵢβᵢ + eᵢ` with `βᵢ` in `[-1, 1]` and
`eᵢ` in the member's error box. The program has these as rows over the variables `x` (free), `βᵢ`
and `eᵢ`: `x - Gᵢβᵢ - eᵢ = cᵢ`, the bounds as rows (`withBoundRows`). Every number of it is a
stored scalar, so no difference of centers is rounded. The certificate check proves in exact
arithmetic that the program is empty (`LinProg.certifyExact`); where it proves nothing the answer is
`false`.

## Inputs
* `zB` – bundle

## Output
* `true` only if the members have no common point
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The variables of the program: the point, then per member its factors and its error. -/
@[step_of ZonoBundle.disjointExact]
abbrev ZonoBundle.step_Var (zB : ZonoBundle (Vec 𝕋 n)) : Type :=
  Fin n ⊕ Σ i : Fin zB.k, Fin (zB.Z i).h ⊕ Fin n

/-- The number of variables. -/
@[step_of ZonoBundle.disjointExact]
def ZonoBundle.step_size (zB : ZonoBundle (Vec 𝕋 n)) : ℕ :=
  n + ∑ i : Fin zB.k, ((zB.Z i).h + n)

/-- The variables numbered: the point first, then the members' blocks. -/
@[step_of ZonoBundle.disjointExact]
def ZonoBundle.step_index (zB : ZonoBundle (Vec 𝕋 n)) :
    ZonoBundle.step_Var zB ≃ Fin (ZonoBundle.step_size zB) :=
  (Equiv.sumCongr (Equiv.refl _)
    ((Equiv.sigmaCongrRight fun _ => finSumFinEquiv).trans finSigmaFinEquiv)).trans
    finSumFinEquiv

/-- The coefficient of variable `v` in the row of member `i` and coordinate `r`. -/
@[step_of ZonoBundle.disjointExact]
def ZonoBundle.step_coeff (zB : ZonoBundle (Vec 𝕋 n)) (i : Fin zB.k) (r : Fin n) :
    ZonoBundle.step_Var zB → 𝕋
  | .inl s => if s = r then one else zero
  | .inr ⟨i', .inl j⟩ => if i' = i then neg ((zB.Z i').G j r) else zero
  | .inr ⟨i', .inr s⟩ => if i' = i ∧ s = r then neg one else zero

/-- The lower bound of a variable: the point is free. -/
@[step_of ZonoBundle.disjointExact]
def ZonoBundle.step_lower (zB : ZonoBundle (Vec 𝕋 n)) : ZonoBundle.step_Var zB → Option 𝕋
  | .inl _ => none
  | .inr ⟨_, .inl _⟩ => some (neg one)
  | .inr ⟨i, .inr s⟩ => some ((zB.Z i).I_error.inf s)

/-- The upper bound of a variable. -/
@[step_of ZonoBundle.disjointExact]
def ZonoBundle.step_upper (zB : ZonoBundle (Vec 𝕋 n)) : ZonoBundle.step_Var zB → Option 𝕋
  | .inl _ => none
  | .inr ⟨_, .inl _⟩ => some one
  | .inr ⟨i, .inr s⟩ => some ((zB.Z i).I_error.sup s)

/-- The equality rows of a common point of the members, one per member and coordinate. -/
@[step_of ZonoBundle.disjointExact]
def ZonoBundle.step_rows (zB : ZonoBundle (Vec 𝕋 n)) : LinProg 𝕋 :=
  let N := ZonoBundle.step_size zB
  let row : Fin (zB.k * n) → Fin zB.k × Fin n := finProdFinEquiv.symm
  { n := N, f := Array.replicate N zero, Aineq := #[], bineq := #[],
    Aeq := Array.ofFn fun q : Fin (zB.k * n * N) =>
      let p := finProdFinEquiv.symm q
      ZonoBundle.step_coeff zB (row p.1).1 (row p.1).2 ((ZonoBundle.step_index zB).symm p.2),
    beq := Array.ofFn fun a : Fin (zB.k * n) => (zB.Z (row a).1).c (row a).2,
    lb := #[], ub := #[] }

/-- The program: the rows, and the bounds of the variables as rows (a scalar need not have an
infinity, so `lb`, `ub` could not leave the point free). -/
@[step_of ZonoBundle.disjointExact]
def ZonoBundle.step_program (zB : ZonoBundle (Vec 𝕋 n)) : LinProg 𝕋 :=
  (ZonoBundle.step_rows zB).withBoundRows
    (Array.ofFn fun v : Fin (ZonoBundle.step_size zB) =>
      ZonoBundle.step_lower zB ((ZonoBundle.step_index zB).symm v))
    (Array.ofFn fun v : Fin (ZonoBundle.step_size zB) =>
      ZonoBundle.step_upper zB ((ZonoBundle.step_index zB).symm v))


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `true` only if the members of the bundle have no common point: the certificate check proves the
program of a common point empty. In dimension `0` the answer is `false`. -/
def ZonoBundle.disjointExact [SoundFloatArithmetic 𝕋] [ToRat 𝕋]
    (zB : ZonoBundle (Vec 𝕋 n)) : Bool :=
  let lp := ZonoBundle.step_program zB
  if 0 < n then
    match lp.certifyExact [(Array.replicate lp.n zero, fun _ => 0, 0)] with
    | .ok [q] => q.2.empty
    | _ => false
  else false

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
