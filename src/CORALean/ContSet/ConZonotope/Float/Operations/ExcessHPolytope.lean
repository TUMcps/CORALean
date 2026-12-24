module

public import CORALean.ContSet.ConZonotope.Float.ConZonotope
public import CORALean.ContSet.HPolytope.Float.Operations.Basic
public import CORALean.Global.LinProg.Certify.Operations.Certify
public import CORALean.Global.LinProg.Certify.Operations.WithBoundRows
public import CORALean.Global.StepOf

@[expose] public section

/-!
# How far a constrained zonotope stays outside a polytope

CORA.cpp's program of `Polytope::is_intersecting`: the least `t` with `A x - t ≤ b`, `Ae x = be`,
`x = c + G β`, `|βⱼ| ≤ 1` and `β` in the constraint of the set, over the variables `t`, `x`, `β`.
Every number of the program is a stored scalar, so nothing is rounded before the solver, and
`LinProg.certify` proves what its answer claims: a lower bound of `t`, or that no such `x` exists.

## Inputs
* `boxRows` – whether `|βⱼ| ≤ 1` enters as rows (a scalar without an infinity) or as bounds
* `cZ` – constrained zonotope
* `P` – H-polytope

## Output
* the certificate of the least `t`, or an error message
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The variables of the program: the excess `t`, the point `x`, the factors `β`. -/
@[step_of ConZonotope.excessHPolytope]
abbrev ConZonotope.step_ExcessVar (cZ : ConZonotope 𝕋 (Vec 𝕋 n)) : Type :=
  Fin 1 ⊕ Fin n ⊕ Fin cZ.h

/-- The variables numbered in this order. -/
@[step_of ConZonotope.excessHPolytope]
def ConZonotope.step_excessIndex (cZ : ConZonotope 𝕋 (Vec 𝕋 n)) :
    ConZonotope.step_ExcessVar cZ ≃ Fin (1 + (n + cZ.h)) :=
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv

/-- The inequality rows: `A x - t ≤ b`, then the set's own on the factors. Not the polytope's work
(data): the stored rows placed into the program. -/
@[step_of ConZonotope.excessHPolytope]
def ConZonotope.step_excessLe (cZ : ConZonotope 𝕋 (Vec 𝕋 n)) (P : HPolytope 𝕋 (Vec 𝕋 n)) :
    Fin P.m ⊕ Fin cZ.P.m → ConZonotope.step_ExcessVar cZ → 𝕋
  | .inl _, .inl _ => neg one
  | .inl i, .inr (.inl k) => P.A i k
  | .inl _, .inr (.inr _) => zero
  | .inr _, .inl _ => zero
  | .inr _, .inr (.inl _) => zero
  | .inr i, .inr (.inr j) => cZ.P.A i j

/-- The equality rows: `Ae x = be`, `x - G β = c`, then the set's own on the factors. Not the
polytope's work (data): the stored rows placed into the program. -/
@[step_of ConZonotope.excessHPolytope]
def ConZonotope.step_excessEq (cZ : ConZonotope 𝕋 (Vec 𝕋 n)) (P : HPolytope 𝕋 (Vec 𝕋 n)) :
    Fin P.me ⊕ Fin n ⊕ Fin cZ.P.me → ConZonotope.step_ExcessVar cZ → 𝕋
  | _, .inl _ => zero
  | .inl i, .inr (.inl k) => P.Ae i k
  | .inl _, .inr (.inr _) => zero
  | .inr (.inl r), .inr (.inl k) => if k = r then one else zero
  | .inr (.inl r), .inr (.inr j) => neg (cZ.G j r)
  | .inr (.inr _), .inr (.inl _) => zero
  | .inr (.inr i), .inr (.inr j) => cZ.P.Ae i j

/-- The rows of the program, row-major, without the bounds of the factors. Not the polytope's work
(data): the right-hand sides placed into the program. -/
@[step_of ConZonotope.excessHPolytope]
def ConZonotope.step_excessRows (cZ : ConZonotope 𝕋 (Vec 𝕋 n)) (P : HPolytope 𝕋 (Vec 𝕋 n)) :
    LinProg 𝕋 :=
  let N := 1 + (n + cZ.h)
  let var := (ConZonotope.step_excessIndex cZ).symm
  let eqRow : Fin (P.me + (n + cZ.P.me)) → Fin P.me ⊕ Fin n ⊕ Fin cZ.P.me := fun a =>
    (finSumFinEquiv.symm a).map id finSumFinEquiv.symm
  { n := N, f := #[],
    Aineq := Array.ofFn fun k : Fin ((P.m + cZ.P.m) * N) =>
      let p := finProdFinEquiv.symm k
      cZ.step_excessLe P (finSumFinEquiv.symm p.1) (var p.2),
    bineq := Array.ofFn fun a : Fin (P.m + cZ.P.m) =>
      Sum.elim P.b cZ.P.b (finSumFinEquiv.symm a),
    Aeq := Array.ofFn fun k : Fin ((P.me + (n + cZ.P.me)) * N) =>
      let p := finProdFinEquiv.symm k
      cZ.step_excessEq P (eqRow p.1) (var p.2),
    beq := Array.ofFn fun a : Fin (P.me + (n + cZ.P.me)) =>
      Sum.elim P.be (Sum.elim cZ.c cZ.P.be) (eqRow a),
    lb := #[], ub := #[] }

/-- The cost: the excess. -/
@[step_of ConZonotope.excessHPolytope]
def ConZonotope.step_excessCost (cZ : ConZonotope 𝕋 (Vec 𝕋 n)) : Array 𝕋 :=
  Array.ofFn fun v : Fin (1 + (n + cZ.h)) => if v.1 = 0 then one else zero

/-- The bound `b` on every factor, none on the excess and the point. -/
@[step_of ConZonotope.excessHPolytope]
def ConZonotope.step_excessBound (cZ : ConZonotope 𝕋 (Vec 𝕋 n)) (b : 𝕋) : Array (Option 𝕋) :=
  Array.ofFn fun v : Fin (1 + (n + cZ.h)) =>
    match (ConZonotope.step_excessIndex cZ).symm v with
    | .inr (.inr _) => some b
    | _ => none

/-- The program with the bounds of the factors, as rows, or as the solver's bounds where an
infinity stands for none. -/
@[step_of ConZonotope.excessHPolytope]
def ConZonotope.step_excessProgram (boxRows : Bool) (cZ : ConZonotope 𝕋 (Vec 𝕋 n))
    (P : HPolytope 𝕋 (Vec 𝕋 n)) : LinProg 𝕋 :=
  let lo := cZ.step_excessBound (neg one)
  let up := cZ.step_excessBound one
  let lp := cZ.step_excessRows P
  -- rows as well where no infinity stands for a missing bound
  if boxRows || !ltStrict zero (divUp one zero : 𝕋) then lp.withBoundRows lo up
  else { lp with
    lb := lo.map (·.getD (neg (divUp one zero))), ub := up.map (·.getD (divUp one zero)) }


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The certificate of the least `t` with `A x - t ≤ b` and `Ae x = be` for a point `x` of the set.
A set with a slack or an error box is refused: the program reads the stored rows exactly. -/
def ConZonotope.excessHPolytope [SoundFloatArithmetic 𝕋] [ToRat 𝕋] (boxRows : Bool)
    (cZ : ConZonotope 𝕋 (Vec 𝕋 n)) (P : HPolytope 𝕋 (Vec 𝕋 n)) :
    Except String (LinProgCertificate 𝕋) := do
  if !(P.isErrFree && cZ.P.isErrFree && HPolytope.isZeroVec cZ.I_error.inf &&
      HPolytope.isZeroVec cZ.I_error.sup) then
    throw "the program of a common point needs sets without slacks and error boxes"
  match ← (cZ.step_excessProgram boxRows P).certify [cZ.step_excessCost] with
  | [q] => pure q.2
  | _ => throw "the program of a common point has one cost"

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
