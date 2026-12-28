module

public import CORALean.DiscrDynamics.MarkovChain.Operations.StretchFloat
public import CORALean.DiscrDynamics.MarkovChain.Operations.Stretch
public import CORALean.DiscrDynamics.MarkovChain.Theorems.ColumnsFloatDense

@[expose] public section

/-!
# The generic `stretch` is the matrix power and the mean

At `ℝ`, `MarkovChain.stretchFloat` on the columns of `T` and `OT` returns the columns of the
matrices of `MarkovChain.stretch`: `T ^ factor` and `OT (∑ k < factor, T ^ k) / factor`, the latter
for every state that has transitions (a column of `T` that is not zero).

## Inputs
* `T` – transition matrix of a step
* `OT` – that over the step
* `factor` – number of steps
* `c` – column
* `i` – row

## Hypotheses
* `factor_pos` – at least one step

## Conclusion
* the columns hold the entries of the stretched matrices
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps
open scoped Matrix

variable {N : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The vector that a sparse column stands for. -/
private def MarkovChain.aux_dense (p : List (Fin N × ℝ)) (j : Fin N) : ℝ :=
  (p.map fun e => if e.1 = j then e.2 else 0).sum

private theorem MarkovChain.aux_dense_cons (e : Fin N × ℝ) (p : List (Fin N × ℝ)) (j : Fin N) :
    MarkovChain.aux_dense (e :: p) j
      = (if e.1 = j then e.2 else 0) + MarkovChain.aux_dense p j := by
  simp [MarkovChain.aux_dense]

/-- One column added: every row gets its entry times the factors. -/
private theorem MarkovChain.aux_column (l : List (Fin N × ℝ)) (s q : ℝ) (sum : Vector ℝ N)
    (i : Fin N) : -- --- CONCL ---
    (l.foldl (fun sum f => sum.set f.1.val (addUp sum[f.1.val] (mulUp (mulUp s f.2) q)) f.1.isLt)
      sum)[i.val] = sum[i.val] + s * MarkovChain.aux_dense l i * q := by -- --- PROOF ---
  -- one stored entry after the other
  induction l generalizing sum with
  | nil => simp [MarkovChain.aux_dense]
  | cons f l ih =>
    rw [List.foldl_cons, ih, MarkovChain.aux_dense_cons, Vector.getElem_set]
    change (if f.1.val = i.val then sum[f.1.val] + s * f.2 * q else sum[i.val]) + _ = _
    by_cases h : f.1 = i
    · subst h
      rw [if_pos rfl, if_pos rfl]
      ring
    · rw [if_neg (Fin.val_ne_of_ne h), if_neg h]
      ring

/-- The entries of a tabulated vector. -/
private def MarkovChain.aux_fun (v : Vector ℝ N) : Fin N → ℝ := fun i => v[i.val]

/-- `aux_add_product` adds `s M p`. -/
private theorem MarkovChain.aux_product (M : Matrix (Fin N) (Fin N) ℝ) (p : List (Fin N × ℝ))
    (s : ℝ) (sum : Vector ℝ N) : -- --- CONCL ---
    MarkovChain.aux_fun (MarkovChain.step_addProductFloat (MarkovChain.columnsFloat M) p s sum)
      = MarkovChain.aux_fun sum + s • (M *ᵥ MarkovChain.aux_dense p) := by -- --- PROOF ---
  -- one column after the other
  induction p generalizing sum with
  | nil =>
    have : MarkovChain.aux_dense ([] : List (Fin N × ℝ)) = 0 := rfl
    simp [MarkovChain.step_addProductFloat, this]
  | cons e p ih =>
    have step : MarkovChain.step_addProductFloat (MarkovChain.columnsFloat M) (e :: p) s sum
        = MarkovChain.step_addProductFloat (MarkovChain.columnsFloat M) p s
          ((MarkovChain.columnsFloat M e.1).foldl (fun sum f =>
            sum.set f.1.val (addUp sum[f.1.val] (mulUp (mulUp s f.2) e.2)) f.1.isLt) sum) := rfl
    rw [step, ih]
    have split : MarkovChain.aux_dense (e :: p)
        = Pi.single e.1 e.2 + MarkovChain.aux_dense p := by
      funext j
      rw [MarkovChain.aux_dense_cons, Pi.add_apply, Pi.single_apply]
      simp only [eq_comm]
    -- row by row: the column of `e` and then the rest
    funext i
    have col : MarkovChain.aux_dense (MarkovChain.columnsFloat M e.1) i = M i e.1 :=
      MarkovChain.columnsFloat_dense M i e.1
    simp only [MarkovChain.aux_fun, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      MarkovChain.aux_column, col, split,
      Matrix.mulVec_add, Matrix.mulVec_single, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
      Matrix.col_apply]
    ring

/-- The nonzero entries of a vector stand for the vector. -/
private theorem MarkovChain.aux_nonzeros (x : Fin N → ℝ) :
    MarkovChain.aux_dense (MarkovChain.nonzerosFloat x) = x :=
  funext fun i => MarkovChain.nonzerosFloat_dense x i

/-- `aux_steps` is the power. -/
private theorem MarkovChain.aux_steps (M : Matrix (Fin N) (Fin N) ℝ) (p : List (Fin N × ℝ))
    (k : ℕ) : -- --- CONCL ---
    MarkovChain.aux_dense (MarkovChain.step_stepsFloat (MarkovChain.columnsFloat M) p k)
      = (M ^ k) *ᵥ MarkovChain.aux_dense p := by -- --- PROOF ---
  -- one step after the other
  induction k with
  | zero => simp [MarkovChain.step_stepsFloat]
  | succ k ih =>
    rw [MarkovChain.step_stepsFloat]
    refine (MarkovChain.aux_nonzeros _).trans ((MarkovChain.aux_product M _ _ _).trans ?_)
    rw [ih, pow_succ', ← Matrix.mulVec_mulVec]
    change _ + (1 : ℝ) • _ = _
    rw [one_smul]
    refine (congrArg (· + _) ?_).trans (zero_add _)
    funext i
    exact Vector.getElem_replicate _

/-- The unit column of state `c` is the unit vector. -/
private theorem MarkovChain.aux_unit (c : Fin N) :
    MarkovChain.aux_dense [(c, (1 : ℝ))] = Pi.single c 1 := by
  funext j
  simp [MarkovChain.aux_dense, Pi.single_apply, eq_comm]

/-- The count of the steps, added up. -/
private theorem MarkovChain.aux_count (k : ℕ) : -- --- CONCL ---
    (List.range k).foldl (fun a (_ : ℕ) => addUp a one) (zero : ℝ) = k := by -- --- PROOF ---
  induction k with
  | zero => exact Nat.cast_zero.symm
  | succ k ih =>
    rw [List.range_succ, List.foldl_concat, ih, Nat.cast_succ]
    rfl


-- =======================================  MAIN THEOREM  ======================================= --

theorem MarkovChain.stretchFloat_eq (T OT : Matrix (Fin N) (Fin N) ℝ) {factor : ℕ}
    (factor_pos : 1 ≤ factor) (c i : Fin N) : -- --- CONCL ---
    let out := MarkovChain.stretchFloat (MarkovChain.columnsFloat T) (MarkovChain.columnsFloat OT)
      factor
    ((out.1 c).map fun e => if e.1 = i then e.2 else 0).sum
        = (MarkovChain.stretch ⟨T, OT⟩ factor).T i c ∧
      ((fun j => T j c) ≠ 0 → ((out.2 c).map fun e => if e.1 = i then e.2 else 0).sum
        = (MarkovChain.stretch ⟨T, OT⟩ factor).OT i c) := by -- --- PROOF ---
  intro out
  -- the column of T over `factor - 1` further steps
  have col : MarkovChain.aux_dense (MarkovChain.columnsFloat T c) = T *ᵥ Pi.single c 1 := by
    funext j
    rw [Matrix.mulVec_single_one]
    exact MarkovChain.columnsFloat_dense T j c
  have hT : MarkovChain.aux_dense (out.1 c) = (T ^ factor) *ᵥ Pi.single c 1 := by
    change MarkovChain.aux_dense (MarkovChain.step_stepsFloat (MarkovChain.columnsFloat T)
      (MarkovChain.columnsFloat T c) (factor - 1)) = _
    rw [MarkovChain.aux_steps, col, Matrix.mulVec_mulVec, ← pow_succ,
      Nat.sub_add_cancel factor_pos]
  refine ⟨?_, fun hc => ?_⟩
  · change MarkovChain.aux_dense (out.1 c) i = (T ^ factor) i c
    rw [hT, Matrix.mulVec_single_one]
    rfl
  -- the mean: the sum of the first `n` terms and the state after `n` steps
  set w : ℝ := divUp one ((List.range factor).foldl (fun a _ => addUp a one) zero) with hw
  have fold : ∀ n : ℕ,
      let r := (List.range n).foldl (fun (acc : Vector ℝ N × List (Fin N × ℝ)) (_ : ℕ) =>
        (MarkovChain.step_addProductFloat (MarkovChain.columnsFloat OT) acc.2 w acc.1,
          MarkovChain.step_stepsFloat (MarkovChain.columnsFloat T) acc.2 1))
        (Vector.replicate N zero, [(c, one)])
      MarkovChain.aux_fun r.1 = w • ((OT * ∑ k ∈ Finset.range n, T ^ k) *ᵥ Pi.single c 1) ∧
        MarkovChain.aux_dense r.2 = (T ^ n) *ᵥ Pi.single c 1 := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [Finset.sum_range_zero, mul_zero, Matrix.zero_mulVec, smul_zero]
        funext i
        exact Vector.getElem_replicate _
      · rw [pow_zero, Matrix.one_mulVec]
        exact MarkovChain.aux_unit c
    -- one more step adds the next term of the sum
    | succ n ih =>
      intro r
      simp only [r, List.range_succ, List.foldl_concat]
      refine ⟨?_, ?_⟩
      · rw [MarkovChain.aux_product, ih.1, ih.2, Finset.sum_range_succ, mul_add,
          Matrix.add_mulVec, smul_add, Matrix.mulVec_mulVec]
      · rw [MarkovChain.aux_steps, ih.2, pow_one, Matrix.mulVec_mulVec, ← pow_succ']
  -- a column that is not zero is stored, so the mean is taken
  have stored : (MarkovChain.columnsFloat T c).isEmpty = false := by
    refine Bool.eq_false_iff.2 fun h => hc (funext fun j => ?_)
    have := MarkovChain.columnsFloat_dense T j c
    rw [List.isEmpty_iff.1 h] at this
    exact this.symm
  have hO : out.2 c = MarkovChain.nonzerosFloat (((List.range factor).foldl
      (fun (acc : Vector ℝ N × List (Fin N × ℝ)) (_ : ℕ) =>
        (MarkovChain.step_addProductFloat (MarkovChain.columnsFloat OT) acc.2 w acc.1,
          MarkovChain.step_stepsFloat (MarkovChain.columnsFloat T) acc.2 1))
      (Vector.replicate N zero, [(c, one)])).1[·.val]) := by
    simp only [out, MarkovChain.stretchFloat, stored, Bool.false_eq_true, if_false, ← hw]
  -- the factor of the mean
  have inv : w = 1 / (factor : ℝ) := by
    rw [hw, MarkovChain.aux_count]
    rfl
  change MarkovChain.aux_dense (out.2 c) i = ((1 / (factor : ℝ)) •
    (OT * ∑ k ∈ Finset.range factor, T ^ k)) i c
  rw [hO, MarkovChain.aux_nonzeros]
  refine (congrFun (fold factor).1 i).trans ?_
  rw [inv, Matrix.mulVec_single_one]
  rfl

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
