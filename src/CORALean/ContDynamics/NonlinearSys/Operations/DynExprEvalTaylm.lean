module

public import CORALean.ContDynamics.NonlinearSys.Definitions.DynExpr
public import CORALean.ContDynamics.NonlinearSys.Operations.DynExprIsRegularCheck
public import CORALean.ContSet.Taylm.Float.Operations.Basic
public import CORALean.ContSet.Taylm.Float.Operations.BoundsMono
public import CORALean.ContSet.Taylm.Float.Operations.ConstSparse
public import CORALean.ContSet.Taylm.Float.Operations.FromRange
public import CORALean.ContSet.Taylm.Float.Operations.PlusMerged
public import CORALean.ContSet.Taylm.Float.Operations.PowBinary
public import CORALean.ContSet.Taylm.Float.Operations.Scale
public import CORALean.ContSet.Taylm.Float.Operations.TimesMerged
public import CORALean.Global.StepOf

@[expose] public section

/-!
# A dynamics tree evaluated on Taylor models

CORA.cpp's `Taylm::evaluate`: sums, products and natural powers by the operations of the models, so
a polynomial keeps its dependency on the variables; a quotient by a constant as a product with its
reciprocal. Every other operation takes the ranges of its operands: a constant model with the
operation's range as its remainder. None where an operation is not certified regular on those ranges
(`DynExpr.isRegularCheck`: a divisor that may be `0`, a root or logarithm of a range that is not
positive, `tan` near a pole) and for a tree with an input or an index outside of `F`.

## Inputs
* `p` – tuning of the elementary functions
* `N` – expansion order of the constants
* `F` – models of the variables

## Output
* model of the tree's value, if every operation is certified regular
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The range of the operation `op` of the variables `x 0`, `x 1` over the ranges `A`, `B`. -/
@[step_of DynExpr.evalTaylm]
def DynExpr.step_opRange (p : ℕ) (op : DynExpr 𝕋) (A B : Interval 𝕋) : Option (Interval 𝕋) :=
  let X : Interval (Vec 𝕋 2) := ⟨![A.inf, B.inf], ![A.sup, B.sup]⟩
  let U : Interval (Vec 𝕋 0) := ⟨Fin.elim0, Fin.elim0⟩
  if op.isRegularCheck p X U then
    let R := op.encloseFloat p X U
    some ⟨R.inf 0, R.sup 0⟩
  else none

/-- The operation on the ranges of its operands, as a model without dependency. -/
@[step_of DynExpr.evalTaylm]
def DynExpr.step_ranged (p : ℕ) (op : DynExpr 𝕋) (A B : Taylm 𝕋 n) : Option (Taylm 𝕋 n) :=
  (step_opRange p op A.boundsMono B.boundsMono).map fun I =>
    Taylm.fromRange n I.inf I.sup A.maxOrder

/-- `A` times a number of `Q`: scaled by the upper end, the width of `Q` paid in the error box. -/
@[step_of DynExpr.evalTaylm]
def DynExpr.step_timesInverse (A : Taylm 𝕋 n) (Q : Interval 𝕋) : Taylm 𝕋 n :=
  let T := A.scale Q.sup
  let e := mulUp (maximum A.boundsMono.sup (FloatOps.neg A.boundsMono.inf)) (subUp Q.sup Q.inf)
  { T with I_error := ⟨addDown T.I_error.inf (FloatOps.neg e), addUp T.I_error.sup e⟩ }

/-- The quotient: a product with the reciprocal for a constant divisor, else by the ranges. -/
@[step_of DynExpr.evalTaylm]
def DynExpr.step_quotient (p : ℕ) (A B : Taylm 𝕋 n) : Option (Taylm 𝕋 n) :=
  (step_opRange p (.div .one (.x 1)) A.boundsMono B.boundsMono).bind fun Q =>
    if B.terms.length ≤ 1 && !ltStrict B.boundsMono.inf B.boundsMono.sup then
      some (step_timesInverse A Q)
    else step_ranged p (.div (.x 0) (.x 1)) A B


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The model of the tree at the models `F` of its variables. -/
def DynExpr.evalTaylm (p N : ℕ) (F : Fin m → Taylm 𝕋 n) : DynExpr 𝕋 → Option (Taylm 𝕋 n)
  | .zero => some (Taylm.constSparse n FloatOps.zero N)
  | .one => some (Taylm.constSparse n FloatOps.one N)
  | .const c => some (Taylm.constSparse n c N)
  | .x i => if h : i < m then some (F ⟨i, h⟩) else none
  | .u _ => none
  -- 1. the operations of the models
  | .add a b => (evalTaylm p N F a).bind fun A => (evalTaylm p N F b).map A.plusMerged
  | .sub a b => (evalTaylm p N F a).bind fun A => (evalTaylm p N F b).map A.minusMerged
  | .mul a b => (evalTaylm p N F a).bind fun A =>
      (evalTaylm p N F b).map fun B => Taylm.timesMerged A.maxOrder A B
  | .neg a => (evalTaylm p N F a).map Taylm.uminus
  | .div a b => (evalTaylm p N F a).bind fun A =>
      (evalTaylm p N F b).bind fun B => step_quotient p A B
  | .pow a k => (evalTaylm p N F a).bind fun A =>
      if 0 ≤ k then some (A.powBinary k.toNat) else step_ranged p (.pow (.x 0) k) A A
  -- 2. the functions, on the range of their operand
  | .sin a => (evalTaylm p N F a).bind fun A => step_ranged p (.sin (.x 0)) A A
  | .cos a => (evalTaylm p N F a).bind fun A => step_ranged p (.cos (.x 0)) A A
  | .exp a => (evalTaylm p N F a).bind fun A => step_ranged p (.exp (.x 0)) A A
  | .sqrt a => (evalTaylm p N F a).bind fun A => step_ranged p (.sqrt (.x 0)) A A
  | .log a => (evalTaylm p N F a).bind fun A => step_ranged p (.log (.x 0)) A A
  | .tan a => (evalTaylm p N F a).bind fun A => step_ranged p (.tan (.x 0)) A A
  | .atan a => (evalTaylm p N F a).bind fun A => step_ranged p (.atan (.x 0)) A A

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
