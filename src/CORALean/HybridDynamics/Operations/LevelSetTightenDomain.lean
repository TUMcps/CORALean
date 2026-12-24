module

public import CORALean.ContDynamics.NonlinearSys.Operations.DynExprIsRegularCheck
public import CORALean.Specification.SyntaxTree.Operations.FunHanPlusFloat
public import CORALean.Specification.SyntaxTree.Operations.FunHanMinusFloat
public import CORALean.Specification.SyntaxTree.Operations.FunHanTimesFloat
public import CORALean.Specification.SyntaxTree.Operations.FunHanPowerFloat
public import CORALean.Specification.SyntaxTree.Operations.FunHanSqrtFloat
public import CORALean.Specification.SyntaxTree.Operations.FunHanExpFloat
public import CORALean.Specification.SyntaxTree.Operations.FunHanLogFloat
public import CORALean.Specification.SyntaxTree.Operations.FunHanSinFloat
public import CORALean.Specification.SyntaxTree.Operations.FunHanCosFloat
public import CORALean.Specification.SyntaxTree.Operations.FunHanTanFloat
public import CORALean.Specification.SyntaxTree.Operations.FunHanAtanFloat
public import CORALean.Specification.SyntaxTree.Operations.PiFloat
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `LevelSet.tightenDomainFloat`: a box cut to the points that can solve `f(x) = 0`

The forward-backward (HC4) contractor on the trees of `DynExpr`: the value `0` is pushed back from
the root over each node's interval extension, by the proven `funHan`s of `syntaxTree.m` (a
quotient narrows its numerator only). A node without a proven inverse here (a negative power,
`tan` off the principal branch, `exp` or `log` above the series' range) passes nothing down, and a
tree not certified regular on the box cuts nothing. Constraints cut in order, each on the box the
previous ones left; `none` says that no point of the box satisfies them all.

## Inputs
* `p` – tuning of the elementary functions
* `k` – Newton steps of `pi`
* `steps` – Newton steps of the roots
* `fs` – constraint trees `f(x) = 0`
* `box` – box of the states

## Output
* the cut box, or none where no point satisfies the constraints
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The range of a tree over the box, its interval extension; a level set has no input. -/
@[step_of LevelSet.tightenDomainFloat]
def LevelSet.step_range (p : ℕ) (B : Interval (Vec 𝕋 n)) (e : DynExpr 𝕋) : Interval (Vec 𝕋 1) :=
  e.encloseFloat p B (Interval.point Fin.elim0 : Interval (Vec 𝕋 0))

/-- `exp` and `log` are inverted only where the node's range stays below the series' bound. -/
@[step_of LevelSet.tightenDomainFloat]
def LevelSet.step_small (p : ℕ) (v : Interval (Vec 𝕋 1)) : Bool :=
  (ToRat.toRat (v.sup 0) ≤ (2 : ℚ) ^ p / 2 : Bool)

/-- `tan` is inverted only on an operand certified inside `(-pi/2, pi/2)`. -/
@[step_of LevelSet.tightenDomainFloat]
def LevelSet.step_principal (p k : ℕ) (v : Interval (Vec 𝕋 1)) : Bool :=
  let halfPi := half (SyntaxTree.piFloat (𝕋 := 𝕋) p k).inf
  ltStrict (neg halfPi) (v.inf 0) && ltStrict (v.sup 0) halfPi

/-- The box `cut` narrowed to where `e` takes a value in `target`, the ranges read over `B`. -/
@[step_of LevelSet.tightenDomainFloat]
def LevelSet.step_backward (p k steps : ℕ) (B : Interval (Vec 𝕋 n)) :
    DynExpr 𝕋 → Interval (Vec 𝕋 1) → Interval (Vec 𝕋 n) → Option (Interval (Vec 𝕋 n))
  | e, target, cut =>
    let F := LevelSet.step_range (𝕋 := 𝕋) (n := n) p B
    -- 1. only values the node takes over the box can reach the target
    let t := Interval.intersection target (F e)
    if ltStrict (t.sup 0) (t.inf 0) then none else
    -- 2. each operation inverts as far as it soundly can
    match e with
    | .x i =>
      if h : i < n then
        some ⟨Function.update cut.inf ⟨i, h⟩ (maximum (t.inf 0) (cut.inf ⟨i, h⟩)),
          Function.update cut.sup ⟨i, h⟩ (minimum (t.sup 0) (cut.sup ⟨i, h⟩))⟩
      else some cut
    -- a binary node: each operand by what the funHan returns
    | .add a b =>
      let P := SyntaxTree.funHanPlusFloat t (F a) (F b)
      (LevelSet.step_backward p k steps B a P.left cut).bind
        (LevelSet.step_backward p k steps B b P.right)
    | .sub a b =>
      let P := SyntaxTree.funHanMinusFloat t (F a) (F b)
      (LevelSet.step_backward p k steps B a P.left cut).bind
        (LevelSet.step_backward p k steps B b P.right)
    | .mul a b =>
      let P := SyntaxTree.funHanTimesFloat t (F a) (F b)
      (LevelSet.step_backward p k steps B a P.left cut).bind
        (LevelSet.step_backward p k steps B b P.right)
    | .div a b =>
      LevelSet.step_backward p k steps B a
        (Interval.intersection (F a) (Interval.times t (F b))) cut
    | .neg a =>
      LevelSet.step_backward p k steps B a (Interval.intersection (F a) (Interval.uminus t)) cut
    -- a unary node: the operand by the inverse
    | .pow a m =>
      if 0 < m then
        match SyntaxTree.funHanPowerFloat steps m.toNat t (F a) with
        | .ok v => LevelSet.step_backward p k steps B a v cut
        | _ => none
      else some cut
    | .sqrt a =>
      match SyntaxTree.funHanSqrtFloat t (F a) with
      | .ok v => LevelSet.step_backward p k steps B a v cut
      | _ => none
    -- exp and log only below the series' bound
    | .exp a =>
      if LevelSet.step_small p (F (.exp a)) then
        match SyntaxTree.funHanExpFloat p k t (F a) with
        | .ok v => LevelSet.step_backward p k steps B a v cut
        | _ => none
      else some cut
    | .log a =>
      if LevelSet.step_small p (F (.log a)) then
        match SyntaxTree.funHanLogFloat p t (F a) with
        | .ok v => LevelSet.step_backward p k steps B a v cut
        | _ => none
      else some cut
    -- the periodic functions
    | .sin a =>
      match SyntaxTree.funHanSinFloat p k t (F a) with
      | .ok v => LevelSet.step_backward p k steps B a v cut
      | _ => none
    | .cos a =>
      match SyntaxTree.funHanCosFloat p k t (F a) with
      | .ok v => LevelSet.step_backward p k steps B a v cut
      | _ => none
    | .tan a =>
      if LevelSet.step_principal p k (F a) then
        match SyntaxTree.funHanTanFloat p k t (F a) with
        | .ok v => LevelSet.step_backward p k steps B a v cut
        | _ => none
      else some cut
    | .atan a =>
      match SyntaxTree.funHanAtanFloat p k t (F a) with
      | .ok v => LevelSet.step_backward p k steps B a v cut
      | _ => none
    | _ => some cut

/-- Whether every bound compares with itself, which a NaN does not. -/
@[step_of LevelSet.tightenDomainFloat]
def LevelSet.step_compares (B : Interval (Vec 𝕋 n)) : Bool :=
  (List.finRange n).all fun i => le (B.inf i) (B.inf i) && le (B.sup i) (B.sup i)

/-- One constraint: `f = 0` pushed back through a regular tree, else the box as it is, and the box
as it is where the step overflows to a NaN, as CORA.cpp drops it. -/
@[step_of LevelSet.tightenDomainFloat]
def LevelSet.step_contract (p k steps : ℕ) (f : DynExpr 𝕋) (B : Interval (Vec 𝕋 n)) :
    Option (Interval (Vec 𝕋 n)) :=
  if f.isRegularCheck p B (Interval.point Fin.elim0 : Interval (Vec 𝕋 0)) then
    (LevelSet.step_backward p k steps B f (Interval.point fun _ => zero) B).map fun C =>
      if LevelSet.step_compares C then C else B
  else some B


-- =====================================  MAIN DEFINITION  ====================================== --

def LevelSet.tightenDomainFloat (p k steps : ℕ) (fs : List (DynExpr 𝕋))
    (box : Interval (Vec 𝕋 n)) : Option (Interval (Vec 𝕋 n)) :=
  fs.foldlM (fun B f => LevelSet.step_contract p k steps f B) box

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
