module

public import CORALean.Global.LinProg.Certify.Operations.Certify
public import CORALean.Global.LinProg.Certify.Definitions.IsCertificate
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.BigOperators

@[expose] public section

/-!
# `LinProg.certify` proves what it claims

Every certificate `certify` returns holds (`IsCertificate`), whatever the solver answered: the
lower bound is below the cost of every feasible point (weak duality with the residual paid over
the bounds of the variables), the point is feasible, the upper bound is above its cost, and an
empty set is empty (the same bound for the cost `0`, positive). Nothing is assumed of
`linprogFloat` or of the repair.

## Inputs
* `lp` – the program
* `costs` – the costs
* `qs` – what `certify` returns

## Hypotheses
* `h` – `certify` returns `qs`

## Conclusion
* every cost's certificate holds
-/

-- Authors:       Claude Opus 5.5
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]

namespace LinProg


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A stored value read exactly is its real value. -/
private theorem aux_cast (a : 𝕋) : ((ToRat.toRat a : ℚ) : ℝ) = toReal a :=
  ToRat.toReal_toRat a

/-- The least `r xⱼ` over the bounds is at most `r xⱼ`. -/
private theorem aux_columnMin_le (lp : LinProg 𝕋) {r t : ℚ} {j : ℕ} {xj : ℝ}
    (h : lp.step_columnMin r j = some t)
    (hl : ∀ l, lp.lowerAt j = some l → toReal l ≤ xj)
    (hu : ∀ u, lp.upperAt j = some u → xj ≤ toReal u) : -- --- CONCL ---
    (t : ℝ) ≤ r * xj := by -- --- PROOF ---
  unfold step_columnMin at h
  split_ifs at h with h0 hpos
  · -- no residual: the term is zero
    cases h
    simp [h0]
  · -- a positive residual takes the lower bound
    obtain ⟨l, hl', rfl⟩ := Option.map_eq_some_iff.mp h
    push_cast
    rw [aux_cast]
    exact mul_le_mul_of_nonneg_left (hl l hl') (by exact_mod_cast hpos.le)
  · -- a negative residual takes the upper bound
    obtain ⟨u, hu', rfl⟩ := Option.map_eq_some_iff.mp h
    push_cast
    rw [aux_cast]
    exact mul_le_mul_of_nonpos_left (hu u hu') (by exact_mod_cast (not_lt.mp hpos))

/-- Weak duality with the residual: the dual value bounds the cost of every feasible point. -/
private theorem aux_dualValue_le (lp : LinProg 𝕋) (c : Array 𝕋) (y z : Array ℚ) {v : ℚ}
    (h : lp.step_dualValue c y z = some v) {x : Fin lp.n → ℝ}
    (hx : x ∈ lp.Feasible) : -- --- CONCL ---
    (v : ℝ) ≤ costOf c x := by -- --- PROOF ---
  obtain ⟨hle, heq, hb⟩ := hx
  unfold step_dualValue at h
  dsimp only at h
  split_ifs at h with hall
  cases h
  set y' : Fin lp.rowsIneq → ℚ := fun i => max (y.getD i 0) 0
  have hy' : ∀ i, (0 : ℝ) ≤ y' i := fun i => by exact_mod_cast le_max_right _ _
  -- every column's term is at most `rⱼ xⱼ`
  have hterm : ∀ j : Fin lp.n,
      (((lp.step_columnMin (lp.step_residual c y z j) j).getD 0 : ℚ) : ℝ)
        ≤ (lp.step_residual c y z j : ℝ) * x j := by
    intro j
    have hs := List.all_eq_true.mp hall j (List.mem_finRange j)
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hs
    rw [ht, Option.getD_some]
    exact aux_columnMin_le lp ht (hb j).1 (hb j).2
  -- the residual's sum splits into the cost and the rows
  have hsplit : (∑ j : Fin lp.n, (lp.step_residual c y z j : ℝ) * x j) = costOf c x +
      (∑ i : Fin lp.rowsIneq, (y' i : ℝ) *
        ∑ j : Fin lp.n, toReal (lp.ineqAt i j) * x j) +
      ∑ k : Fin lp.rowsEq, ((z.getD k 0 : ℚ) : ℝ) *
        ∑ j : Fin lp.n, toReal (lp.eqAt k j) * x j := by
    -- column by column, then the double sums swapped
    have hj : ∀ j : Fin lp.n, (lp.step_residual c y z j : ℝ) * x j =
        toReal (c.getD j zero) * x j +
          (∑ i : Fin lp.rowsIneq, (y' i : ℝ) * (toReal (lp.ineqAt i j) * x j)) +
          ∑ k : Fin lp.rowsEq, ((z.getD k 0 : ℚ) : ℝ) * (toReal (lp.eqAt k j) * x j) := by
      intro j
      simp only [step_residual, y', Rat.cast_add, Rat.cast_sum, Rat.cast_mul, aux_cast, add_mul,
        Finset.sum_mul, mul_assoc]
    rw [Finset.sum_congr rfl fun j _ => hj j, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_comm (s := Finset.univ (α := Fin lp.n)) (t := Finset.univ (α := Fin lp.rowsIneq)),
      Finset.sum_comm (s := Finset.univ (α := Fin lp.n)) (t := Finset.univ (α := Fin lp.rowsEq))]
    simp only [costOf, Finset.mul_sum]
  -- each inequality row weakens to its right-hand side, each equality row is its right-hand side
  have hI : (∑ i : Fin lp.rowsIneq, (y' i : ℝ) * ∑ j : Fin lp.n, toReal (lp.ineqAt i j) * x j)
      ≤ ∑ i : Fin lp.rowsIneq, (y' i : ℝ) * toReal (lp.bineq.getD i zero) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hle i) (hy' i)
  have hE : (∑ k : Fin lp.rowsEq, ((z.getD k 0 : ℚ) : ℝ) *
      ∑ j : Fin lp.n, toReal (lp.eqAt k j) * x j)
      = ∑ k : Fin lp.rowsEq, ((z.getD k 0 : ℚ) : ℝ) * toReal (lp.beq.getD k zero) :=
    Finset.sum_congr rfl fun k _ => by rw [heq k]
  have hT := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm j
  simp only [Rat.cast_add, Rat.cast_sub, Rat.cast_neg, Rat.cast_sum, Rat.cast_mul, aux_cast]
  simp only [y'] at hI hsplit
  linarith

/-- The checked rounding down is at most its value. -/
private theorem aux_roundDown_le {q : ℚ} {v : 𝕋}
    (h : step_roundDownChecked q = some v) : -- --- CONCL ---
    toReal v ≤ (q : ℝ) := by -- --- PROOF ---
  unfold step_roundDownChecked at h
  dsimp only at h
  -- whichever candidate, it is kept only if it is at most `q`
  have hq := List.find?_some h
  simp only [decide_eq_true_eq] at hq
  rw [← aux_cast]
  exact_mod_cast hq

/-- The checked rounding up is at least its value. -/
private theorem aux_le_roundUp {q : ℚ} {v : 𝕋}
    (h : step_roundUpChecked q = some v) : -- --- CONCL ---
    (q : ℝ) ≤ toReal v := by -- --- PROOF ---
  unfold step_roundUpChecked at h
  dsimp only at h
  -- whichever candidate, it is kept only if it is at least `q`
  have hq := List.find?_some h
  simp only [decide_eq_true_eq] at hq
  rw [← aux_cast]
  exact_mod_cast hq

/-- A point the exact check accepts has `n` entries and is feasible. -/
private theorem aux_isFeasiblePoint (lp : LinProg 𝕋) {p : Array 𝕋}
    (h : lp.step_isFeasiblePoint p = true) : -- --- CONCL ---
    p.size = lp.n ∧
      (fun j : Fin lp.n => toReal (p.getD j zero)) ∈ lp.Feasible := by -- --- PROOF ---
  simp only [step_isFeasiblePoint, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_finRange, true_implies, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hn, hI⟩, hE⟩, hB⟩ := h
  refine ⟨hn, fun i => ?_, fun i => ?_, fun j => ⟨fun l hl => ?_, fun u hu => ?_⟩⟩
  · have := hI i
    simp only [← aux_cast]
    exact_mod_cast this
  · have := hE i
    simp only [← aux_cast]
    exact_mod_cast this
  · have := (hB j).1
    rw [hl] at this
    simp only [decide_eq_true_eq] at this
    simp only [← aux_cast]
    exact_mod_cast this
  · have := (hB j).2
    rw [hu] at this
    simp only [decide_eq_true_eq] at this
    simp only [← aux_cast]
    exact_mod_cast this

/-- A Farkas certificate the check accepts proves the set empty. -/
private theorem aux_certifyEmpty (lp : LinProg 𝕋)
    (h : lp.step_certifyEmpty = true) : -- --- CONCL ---
    lp.Feasible = ∅ := by -- --- PROOF ---
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  unfold step_certifyEmpty at h
  dsimp only at h
  split at h
  · split_ifs at h
    split at h
    · rename_i v hv
      have hle := aux_dualValue_le lp #[] _ _ hv hx
      have hc : costOf (#[] : Array 𝕋) x = 0 := by
        simp [costOf, toReal_zero]
      have hpos : (0 : ℝ) < v := by exact_mod_cast of_decide_eq_true h
      linarith
    · exact absurd h Bool.false_ne_true
  · exact absurd h Bool.false_ne_true

/-- Each cost's certificate holds, whatever the solver's result. -/
private theorem aux_certifyCost (lp : LinProg 𝕋) (c : Array 𝕋) (r : Option (LinProgResult 𝕋))
    {empty : Bool} (he : empty = true → lp.Feasible = ∅) : -- --- CONCL ---
    lp.IsCertificate c (lp.step_certifyCost c r empty) := by -- --- PROOF ---
  -- the certificate with no bound and no point
  have hnone : lp.IsCertificate c { lower := none, upper := none, point := none, empty } :=
    ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h), he⟩
  rcases r with _ | r
  · exact hnone
  by_cases hopt : r.status = .optimal
  · simp only [step_certifyCost, hopt, if_true]
    refine ⟨fun v hv x hx => ?_, fun p hp => ?_, fun u hu => ?_, he⟩
    · -- the lower bound: weak duality, rounded down
      obtain ⟨q, hq, hv⟩ := Option.bind_eq_some_iff.mp hv
      exact le_trans (aux_roundDown_le hv) (aux_dualValue_le lp c _ _ hq hx)
    · -- the point: checked exactly
      by_cases hpt : lp.step_isFeasiblePoint r.x = true
      · simp only [hpt, if_true, Option.some.injEq] at hp
        subst hp
        exact aux_isFeasiblePoint lp hpt
      · simp only [hpt, if_false, reduceCtorEq] at hp
    · -- the upper bound: the point's exact cost, rounded up
      by_cases hpt : lp.step_isFeasiblePoint r.x = true
      · simp only [hpt, if_true, Option.bind_some] at hu
        obtain ⟨_, hmem⟩ := aux_isFeasiblePoint lp hpt
        refine ⟨_, hmem, le_trans (le_of_eq ?_) (aux_le_roundUp hu)⟩
        simp only [step_costAt, costOf, Rat.cast_sum, Rat.cast_mul, aux_cast]
      · simp only [hpt, if_false, Option.bind_none, reduceCtorEq] at hu
  · simp only [step_certifyCost, hopt, if_false]
    exact hnone


-- =======================================  MAIN THEOREM  ======================================= --

theorem certify_sound (lp : LinProg 𝕋) (costs : List (Array 𝕋))
    {qs : List (Array 𝕋 × LinProgCertificate 𝕋)}
    (h : lp.certify costs = .ok qs) : -- --- CONCL ---
    ∀ q ∈ qs, lp.IsCertificate q.1 q.2 := by -- --- PROOF ---
  unfold certify at h
  cases hrs : linprogFloat lp costs with
  | error e => simp [hrs] at h
  | ok rs =>
    simp only [hrs, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    subst h
    intro q hq
    obtain ⟨⟨c, k⟩, _, rfl⟩ := List.mem_map.mp hq
    refine aux_certifyCost lp c _ fun he => aux_certifyEmpty lp ?_
    exact (Bool.and_eq_true _ _).mp he |>.2

end LinProg

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
