module

public import CORALean.Specification.STL.Operations.TreePolytope2stlFloat
public import CORALean.Specification.STL.Operations.TreeToReal
public import CORALean.Specification.STL.Theorems.TreeSatConjoin
public import CORALean.Specification.STL.Theorems.Basic

@[expose] public section

/-!
# The float `polytope2stl` describes the stored rows

The tree that `STL.Tree.polytope2stlFloat` builds is satisfied by a trace exactly when its initial
state meets the stored rows `A x <= b`, `Ae x = be` as reals. Nothing rounds: the tree keeps the
entries, so the statement holds for every run at every float scalar.

## Inputs
* `P` – float halfspace polytope
* `ξ` – trace

## Hypotheses
* none

## Conclusion
* the formula holds iff the initial state meets the rows of `P`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float SoundFloatArithmetic
open scoped BigOperators NNReal

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ExactLe 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

omit [ExactLe 𝕋] in
/-- The reals of a sum node are those of the operands. -/
private theorem STL.Tree.aux_toReal_plus (e₁ e₂ : STL.Expr 𝕋 n) (x : Fin n → ℝ) :
    (STL.Expr.plus e₁ e₂).toReal.eval x = e₁.toReal.eval x + e₂.toReal.eval x := by
  cases e₁ <;> simp [STL.Expr.plus, STL.Expr.toReal, STL.Expr.map, STL.Expr.eval, add_comm]

/-- The term of one column of a row. -/
private theorem STL.Tree.aux_toReal_term (a : 𝕋) (j : Fin n) (x : Fin n → ℝ) :
    (if (ExactLe.le a FloatOps.one && ExactLe.le FloatOps.one a) = true then STL.Expr.var j
      else STL.Expr.times (.num a) (.var j) : STL.Expr 𝕋 n).toReal.eval x
      = SoundFloatArithmetic.toReal a * x j := by
  split_ifs with h
  · rw [Bool.and_eq_true, ExactLe.le_iff, ExactLe.le_iff, toReal_one] at h
    simp [STL.Expr.toReal, STL.Expr.map, STL.Expr.eval, le_antisymm h.1 h.2]
  · simp [STL.Expr.times, STL.Expr.toReal, STL.Expr.map, STL.Expr.eval]

/-- The left-hand side of a row: the sum over the columns, and no expression only for zeros. -/
private theorem STL.Tree.aux_lhs (a : Fin n → 𝕋) (x : Fin n → ℝ) (L : List (Fin n))
    (acc : Option (STL.Expr 𝕋 n)) : -- --- CONCL ---
    let r := L.foldl (fun acc j =>
      if (ExactLe.le (a j) FloatOps.zero && ExactLe.le FloatOps.zero (a j)) = true then acc
      else some (acc.elim
        (if (ExactLe.le (a j) FloatOps.one && ExactLe.le FloatOps.one (a j)) = true then
          STL.Expr.var j else STL.Expr.times (.num (a j)) (.var j))
        (STL.Expr.plus · (if (ExactLe.le (a j) FloatOps.one && ExactLe.le FloatOps.one (a j)) = true
          then STL.Expr.var j else STL.Expr.times (.num (a j)) (.var j))))) acc
    r.elim 0 (fun e => e.toReal.eval x)
        = acc.elim 0 (fun e => e.toReal.eval x)
          + (L.map fun j => SoundFloatArithmetic.toReal (a j) * x j).sum
      ∧ (r = none → acc = none ∧ ∀ j ∈ L,
        SoundFloatArithmetic.toReal (a j) = 0) := by -- --- PROOF ---
  -- column by column: a zero entry adds nothing, any other one its term
  induction L generalizing acc with
  | nil => simp
  | cons j L ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    by_cases hz : (ExactLe.le (a j) FloatOps.zero && ExactLe.le FloatOps.zero (a j)) = true
    · have h0 : SoundFloatArithmetic.toReal (a j) = 0 := by
        rw [Bool.and_eq_true, ExactLe.le_iff, ExactLe.le_iff, toReal_zero] at hz
        exact le_antisymm hz.1 hz.2
      rw [if_pos hz]
      refine ⟨by rw [(ih acc).1, h0]; ring, fun h => ?_⟩
      exact ⟨((ih acc).2 h).1, by simpa [h0] using ((ih acc).2 h).2⟩
    · rw [if_neg hz]
      refine ⟨?_, fun h => absurd ((ih _).2 h).1 (by simp)⟩
      rw [(ih _).1]
      cases acc with
      | none => simp only [Option.elim, STL.Tree.aux_toReal_term, zero_add]
      | some e =>
        simp only [Option.elim, STL.Tree.aux_toReal_plus, STL.Tree.aux_toReal_term, add_assoc]

/-- One row of the float tree. -/
private theorem STL.Tree.aux_sat_row (below : Bool) (a : Fin n → 𝕋) (c : 𝕋)
    (ξ : ℝ≥0 → Fin n → ℝ) : -- --- CONCL ---
    (STL.Tree.step_halfspace2setFloat below a c).toReal.Satisfies ξ ↔
      (if below then ∑ j, SoundFloatArithmetic.toReal (a j) * ξ 0 j
          ≤ SoundFloatArithmetic.toReal c
        else SoundFloatArithmetic.toReal c
          ≤ ∑ j, SoundFloatArithmetic.toReal (a j) * ξ 0 j) := by -- --- PROOF ---
  -- the left-hand side is the row's sum, or there is none for a row of zeros
  have h := STL.Tree.aux_lhs a (ξ 0) (List.finRange n) none
  simp only [Option.elim_none, zero_add, ← Fin.sum_univ_def] at h
  unfold STL.Tree.step_halfspace2setFloat
  simp only
  split
  · rename_i e he
    rw [he] at h
    have hs : e.toReal.eval (ξ 0) = ∑ j, SoundFloatArithmetic.toReal (a j) * ξ 0 j := by
      simpa using h.1
    cases below <;>
      simp [STL.Tree.toReal, STL.Tree.map, STL.Tree.Satisfies, STL.Cmp.Relates,
        show e.map SoundFloatArithmetic.toReal = e.toReal from rfl, hs, STL.Expr.map,
        STL.Expr.eval]
  -- the truth value of the comparison with zero
  · rename_i he
    have h0 : ∑ j, SoundFloatArithmetic.toReal (a j) * ξ 0 j = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [(h.2 he).2 j (List.mem_finRange j), zero_mul]
    rw [h0]
    cases below <;>
      simp only [Bool.false_eq_true, if_false, if_true, ExactLe.le_iff, toReal_zero] <;>
      split_ifs with hc <;>
      simp [STL.Tree.toReal, STL.Tree.map, STL.Tree.Satisfies, hc]

omit [ExactLe 𝕋] in
/-- The reals of a conjunction of a list hold iff those of every member do. -/
private theorem STL.Tree.aux_sat_conjoin (L : List (STL.Tree 𝕋 𝕋 n))
    (ξ : ℝ≥0 → Fin n → ℝ) : -- --- CONCL ---
    (STL.Tree.conjoin L).toReal.Satisfies ξ ↔
      ∀ φ ∈ L, φ.toReal.Satisfies ξ := by -- --- PROOF ---
  -- the reals of the fold are the fold of the reals
  have fold : ∀ (L : List (STL.Tree 𝕋 𝕋 n)) (acc : Option (STL.Tree 𝕋 𝕋 n)),
      (L.foldl (fun res c => some (res.elim c fun r => .and r c)) acc).map STL.Tree.toReal
        = (L.map STL.Tree.toReal).foldl (fun res c => some (res.elim c fun r => .and r c))
          (acc.map STL.Tree.toReal) := by
    intro L
    induction L with
    | nil => intro acc; rfl
    | cons φ L ih =>
      intro acc
      rw [List.foldl_cons, ih, List.map_cons, List.foldl_cons]
      cases acc <;> rfl
  -- so are those of the conjunction
  have eq : (STL.Tree.conjoin L).toReal = STL.Tree.conjoin (L.map STL.Tree.toReal) := by
    have h := fold L none
    unfold STL.Tree.conjoin
    rw [show (L.map STL.Tree.toReal).foldl _ none = _ from h.symm]
    generalize L.foldl (fun res c => some (res.elim c fun r => STL.Tree.and r c)) none = o
    cases o <;> rfl
  rw [eq, STL.Tree.sat_conjoin, List.forall_mem_map]


-- =======================================  MAIN THEOREM  ======================================= --

theorem STL.Tree.sat_polytope2stlFloat (P : HPolytope 𝕋 (Vec 𝕋 n))
    (ξ : ℝ≥0 → Fin n → ℝ) : -- --- CONCL ---
    (STL.Tree.polytope2stlFloat P).toReal.Satisfies ξ ↔
      (∀ i, ∑ j, SoundFloatArithmetic.toReal (P.A i j) * ξ 0 j
        ≤ SoundFloatArithmetic.toReal (P.b i)) ∧
      ∀ i, ∑ j, SoundFloatArithmetic.toReal (P.Ae i j) * ξ 0 j
        = SoundFloatArithmetic.toReal (P.be i) := by -- --- PROOF ---
  unfold STL.Tree.polytope2stlFloat
  simp only [STL.Tree.aux_sat_conjoin, List.forall_mem_append, List.forall_mem_map,
    List.mem_finRange, true_implies, STL.Tree.aux_sat_row, if_true, Bool.false_eq_true, if_false]
  -- an equality is its two inequalities
  simp only [le_antisymm_iff, forall_and, and_assoc]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
