module

public import CORALean.Specification.STL.Operations.Basic
public import CORALean.Specification.STL.Operations.TreeScaleTimeFloat

@[expose] public section

/-!
# Sampled time, at float, in CORA.cpp's order

CORA.cpp's `Stl::sampled_time(dt, nnf)` without predicate tables (the form `stl2rtl` uses): the
negation normal form (if `nnf`), the windows counted in steps (`STL.Tree.scaleTimeFloat` with
`unit = 1`), the rewriting of CORA.cpp's `Rewriter` ([1, Table 1]: until and
release unrolled one step at a time, finally and globally over more than one step as until and
release, nested windows of one step merged), then `eliminateTrueFalse`. The rewriting is not
structural, so it runs on `fuel` and is `none` when the fuel runs out; a negated temporal formula
(left by `nnf = false`) is `none` as well, where CORA.cpp reads a missing operand. The windows are
whole numbers of steps after the scaling, so their arithmetic is exact.

## Inputs
* `tol` – the tolerance of a whole number of steps
* `dt` – time step
* `nnf` – whether to take the negation normal form first
* `fuel` – the most rewriting steps
* `φ` – formula

## Output
* the formula in sampled time, or none

## References

* [1] [H. Roehm, J. Oehlerking, T. Heinz and M. Althoff. "STL Model Checking of Continuous and
      Hybrid Systems". Proceedings of the International Symposium on Automated Technology for
      Verification and Analysis,
      2016.](../../../../../references/2016/roehm-atva-stl-model-checking.md)
-/

-- Authors:       Claude Opus 5.5
-- Written:       17-December-2026
-- Last update:   30-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ExactLe 𝕋] [ToRat 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- `Rewriter::aux_rewrite(phi, std::nullopt)` of CORA.cpp's `sampled_time`, on `fuel` steps. -/
@[step_of STL.Tree.sampledTimeFloat]
def STL.Tree.step_sampledRewriteFloat : ℕ → STL.Tree 𝕋 𝕋 n → Option (STL.Tree 𝕋 𝕋 n)
  | 0, _ => none
  | fuel + 1, φ =>
    let rw : STL.Tree 𝕋 𝕋 n → Option (STL.Tree 𝕋 𝕋 n) := STL.Tree.step_sampledRewriteFloat fuel
    -- the numbers of the windows: 0, 1, b - 1, max(a - 1, 0), and the window of one step
    let eq (a b : 𝕋) : Bool := ExactLe.le a b && ExactLe.le b a
    let isZero (a : 𝕋) : Bool := eq a zero
    let dec (a : 𝕋) : 𝕋 := addUp a (neg one)
    let F (ψ : STL.Tree 𝕋 𝕋 n) : STL.Tree 𝕋 𝕋 n := .finally zero one ψ
    let G (ψ : STL.Tree 𝕋 𝕋 n) : STL.Tree 𝕋 𝕋 n := .globally zero one ψ
    let X (ψ : STL.Tree 𝕋 𝕋 n) : STL.Tree 𝕋 𝕋 n := .next one ψ
    let isStep (a b : 𝕋) : Bool := isZero a && eq b one
    -- a release from one step on: the time 1 may be the release's own, so no disjunct looks there
    let early (a : 𝕋) : Bool := ExactLe.le a one
    -- an until or release under one step of finally or globally
    let binaryUnder (a b : 𝕋) : STL.Tree 𝕋 𝕋 n → Bool
      | .until _ d _ _ | .release _ d _ _ => !ExactLe.le d zero && isStep a b
      | _ => false
    -- an until or release under finally, unrolled one step
    let finallyOf : STL.Tree 𝕋 𝕋 n → Option (STL.Tree 𝕋 𝕋 n)
      | .until c d p1 p2 =>
        let rest : STL.Tree 𝕋 𝕋 n :=
          .and (.and p1 (G p1)) (F (.until (maximum (dec c) zero) (dec d) p1 p2))
        rw (if isZero c then .or (F p2) (.and (G p1) (X (.or p2 rest)))
          else .and (G p1) (X rest))
      | .release c d p1 p2 =>
        let rel := F (.release (maximum (dec c) zero) (dec d) p1 p2)
        rw (if isZero c then
            .or (F (.and p1 p2)) (.and (G p2) (X (.and p2 (.or p1 (.and (G p2) rel)))))
          else .or (F p1) (X (.or (if early c then p1 else .or p1 (F p1)) rel)))
      | ψ => some ψ
    -- the same under globally
    let globallyOf : STL.Tree 𝕋 𝕋 n → Option (STL.Tree 𝕋 𝕋 n)
      | .until c d p1 p2 =>
        let rest : STL.Tree 𝕋 𝕋 n :=
          .and (.and p1 (G p1)) (G (.until (maximum (dec c) zero) (dec d) p1 p2))
        rw (if isZero c then .or (G p2) (.and (G p1) (X (.or p2 rest)))
          else .and (G p1) (X rest))
      | .release c d p1 p2 =>
        let rel := G (.release (maximum (dec c) zero) (dec d) p1 p2)
        rw (if isZero c then
            .and (G p2) (.or (G p1) (X (.and p2 (.or p1 (.and (G p2) rel)))))
          else .or (G p1) (X (if early c then rel else .or p1 rel)))
      | ψ => some ψ
    if !φ.temporal then some φ else
    match φ with
    -- until and release: one step unrolled
    | .until a b p1 p2 =>
      if isZero a && isZero b then rw p2
      else if isZero a then
        rw (.or p2 (.and (.and p1 (G p1)) (.or (F p2) (X (.until zero (dec b) p1 p2)))))
      else rw (.and (.and p1 (G p1)) (X (.until (dec a) (dec b) p1 p2)))
    | .release a b p1 p2 =>
      if isZero a && isZero b then rw p2
      else if isZero a then
        rw (.and p2 (.or p1 (.and (G p2) (.or (F p1) (X (.release zero (dec b) p1 p2))))))
      else rw (.or (if early a then p1 else .or p1 (F p1)) (X (.release (dec a) (dec b) p1 p2)))
    -- finally: next out, one step through & and |, more than one step as until
    | .finally a b l =>
      match l with
      | .next c l' => rw (.next c (.finally a b l'))
      | .and l₁ l₂ =>
        if l.temporal && isStep a b then rw (.or (.and (G l₁) (F l₂)) (.and (F l₁) (G l₂)))
        else if !isStep a b then rw (.until a b .tt l)
        else if l.temporal then (rw l).bind fun l' => rw (.finally a b l') else some φ
      | .or l₁ l₂ =>
        if l.temporal && isStep a b then rw (.or (F l₁) (F l₂))
        else if !isStep a b then rw (.until a b .tt l)
        else if l.temporal then (rw l).bind fun l' => rw (.finally a b l') else some φ
      | _ =>
        if binaryUnder a b l then finallyOf l
        else if !isStep a b then rw (.until a b .tt l)
        else match l with
          | .finally c d l' => if isStep c d then rw (.finally a b (.until c d .tt l'))
            else (rw l).bind fun l'' => rw (.finally a b l'')
          | .globally c d l' => if isStep c d then rw (.finally a b (.release c d .ff l'))
            else (rw l).bind fun l'' => rw (.finally a b l'')
          | _ => if l.temporal then (rw l).bind fun l' => rw (.finally a b l') else some φ
    -- globally: the same, more than one step as release
    | .globally a b l =>
      match l with
      | .next c l' => rw (.next c (.globally a b l'))
      | .and l₁ l₂ =>
        if l.temporal && isStep a b then rw (.and (G l₁) (G l₂))
        else if !isStep a b then rw (.release a b .ff l)
        else if l.temporal then (rw l).bind fun l' => rw (.globally a b l') else some φ
      | .or l₁ l₂ =>
        if l.temporal && isStep a b then rw (.or (G l₁) (G l₂))
        else if !isStep a b then rw (.release a b .ff l)
        else if l.temporal then (rw l).bind fun l' => rw (.globally a b l') else some φ
      | _ =>
        if binaryUnder a b l then globallyOf l
        else if !isStep a b then rw (.release a b .ff l)
        else match l with
          | .globally c d l' => if isStep c d then rw (.globally a b (.release c d .ff l'))
            else (rw l).bind fun l'' => rw (.globally a b l'')
          | .finally c d l' => if isStep c d then rw (.globally a b (.until c d .tt l'))
            else (rw l).bind fun l'' => rw (.globally a b l'')
          | _ => if l.temporal then (rw l).bind fun l' => rw (.globally a b l') else some φ
    -- next: its operand, a constant without the next
    | .next a l => (rw l).map fun l' => match l' with
      | .tt => .tt
      | .ff => .ff
      | _ => .next a l'
    -- & and |: a constant absorbs or drops
    | .and l r => (rw l).bind fun l' => match l' with
      | .ff => some .ff
      | _ => (rw r).map fun r' => match l', r' with
        | _, .ff => .ff
        | .tt, _ => r'
        | _, .tt => l'
        | _, _ => .and l' r'
    | .or l r => (rw l).bind fun l' => match l' with
      | .tt => some .tt
      | _ => (rw r).map fun r' => match l', r' with
        | _, .tt => .tt
        | .ff, _ => r'
        | _, .ff => l'
        | _, _ => .or l' r'
    | _ => none


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `Stl::sampled_time(dt, nnf)` of CORA.cpp, without predicate tables. -/
def STL.Tree.sampledTimeFloat (tol dt : 𝕋) (nnf : Bool) (fuel : ℕ) (φ : STL.Tree 𝕋 𝕋 n) :
    Option (STL.Tree 𝕋 𝕋 n) :=
  -- 1. the negation normal form, 2. the windows in steps
  let scaled := STL.Tree.scaleTimeFloat tol dt one (if nnf then φ.negationNormalForm else φ)
  -- 3. the rewriting, 4. true and false simplified away
  (STL.Tree.step_sampledRewriteFloat fuel scaled).map STL.Tree.eliminateTrueFalse

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
