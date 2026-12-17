module

public import CORALean.Specification.Rtl.Rtl
public import CORALean.Specification.STL.Operations.TreeCombineNextFloat
public import CORALean.Specification.STL.Operations.TreeConjunctiveNormalForm
public import CORALean.Specification.STL.Operations.TreeSampledTimeFloat

@[expose] public section

/-!
# stl2rtl, at float, in CORA.cpp's order

CORA.cpp's `Stl::stl2rtl(dt, is_sampled)` ([1, Lemma 4]): the formula in sampled
time (`STL.Tree.sampledTimeFloat`, unless `isSampled`), next combined (`combineNextFloat`), at most
`1e5` clauses in its conjunctive normal form (counted on the negation normal form), and each
clause of that form converted by [1, Lemma 2]. The disjuncts of a clause are grouped by the step
of their next (rounded, 0 without one, ascending); in a group the operands of finally become one
disjunction `rho`, read over the step (`next(a + 0.5)`), each globally its operand or `rho`, the
rest at the time point (`next(a)`). The result is the conjunction of the clauses, and the clauses.

## Inputs
* `tol` – the tolerance of a whole number of steps
* `dt` – time step
* `isSampled` – whether the formula is in sampled time already
* `fuel` – the most rewriting steps
* `φ` – formula

## Output
* the RTL formula and its clauses, or why there is none

## References

* [1] [H. Roehm, J. Oehlerking, T. Heinz and M. Althoff. "STL Model Checking of Continuous and
      Hybrid Systems". Proceedings of the International Symposium on Automated Technology for
      Verification and Analysis,
      2016.](../../../../../references/2016/roehm-atva-stl-model-checking.md)
-/

-- Authors:       Claude Opus 5.5
-- Written:       17-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ExactLe 𝕋] [ToRat 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `Stl::stl2rtl(dt, is_sampled)` of CORA.cpp. -/
def STL.Tree.stl2rtlFloat (tol dt : 𝕋) (isSampled : Bool) (fuel : ℕ) (φ : STL.Tree 𝕋 𝕋 n) :
    Except String (Rtl 𝕋 (STL.Tree 𝕋 𝕋 n) × List (List (Rtl 𝕋 (STL.Tree 𝕋 𝕋 n)))) := do
  -- 1. sampled time of step dt
  let sampled ← if isSampled then pure φ else
    match STL.Tree.sampledTimeFloat tol dt true fuel φ with
    | some ψ => pure ψ
    | none => throw "sampled_time: the rewriting did not end (fuel), or a negated temporal formula"
  -- 2. next combined, and the normal form not too large: & adds clauses, | multiplies them
  let combined := sampled.combineNextFloat
  let rec size : STL.Tree 𝕋 𝕋 n → ℕ
    | .and a b => size a + size b
    | .or a b => size a * size b
    | .next _ a => size a
    | _ => 1
  if 100000 < size combined.negationNormalForm then
    throw "the conjunctive normal form of the formula in sampled time has more than 1e5 clauses"
  -- 3. each clause of the conjunctive normal form by [1, Lemma 2]
  let int (k : ℤ) : 𝕋 := if 0 ≤ k then ratUp (k : ℚ) else neg (ratUp ((-k : ℤ) : ℚ))
  let rnd (v : 𝕋) : ℤ :=
    let q := ToRat.toRat v
    if 0 ≤ q then ⌊q + 1 / 2⌋ else -⌊-q + 1 / 2⌋
  let convert (clause : STL.Tree 𝕋 𝕋 n) : List (Rtl 𝕋 (STL.Tree 𝕋 𝕋 n)) :=
    -- the disjuncts by the step of their next, the next removed, the steps ascending
    let ds := (clause.getClauses true).map fun d => match d with
      | .next a ψ => (rnd a, ψ)
      | _ => (0, d)
    let steps := (ds.map (·.1)).dedup.mergeSort (· ≤ ·)
    steps.flatMap fun k =>
      let group := (ds.filter (·.1 = k)).map (·.2)
      let a := int k
      let over := addUp a (half one)
      -- the operands of finally joined; globally and the rest one by one
      let rho := group.foldl (fun r d => match d with
        | .finally _ _ ψ => some (r.elim ψ (.or · ψ))
        | _ => r) none
      let glob := group.filterMap fun d => match d with
        | .globally _ _ ψ => some ψ
        | _ => none
      let rest := group.filter fun d => match d with
        | .finally .. | .globally .. => false
        | _ => true
      (rho.map fun r => Rtl.next over (.all r)).toList ++
        glob.map (fun g => Rtl.next over (.all (rho.elim g (.or g ·)))) ++
        rest.map fun d => Rtl.next a (.all d)
  let clauses := (combined.conjunctiveNormalForm.getClauses false).map convert
  -- 4. the conjunction of the clauses, each the disjunction of its disjuncts
  let any (c : List (Rtl 𝕋 (STL.Tree 𝕋 𝕋 n))) : Option (Rtl 𝕋 (STL.Tree 𝕋 𝕋 n)) :=
    c.foldl (fun r d => some (r.elim d (.or · d))) none
  let res := clauses.foldl (fun r c => match any c with
    | some x => some (r.elim x (.and · x))
    | none => r) none
  pure (res.getD (.all .tt), clauses)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
