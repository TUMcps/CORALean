module

public import CORALean.Global.LinProg.Certify.Operations.CertifyExact
public import CORALean.Global.LinProg.Certify.Definitions.IsAffineCertificate
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.BigOperators

@[expose] public section

/-!
# `LinProg.certifyExact` proves what it claims

Every certificate it returns holds of the function `o + qᵀx` of its cost, whatever the solver
answered: the lower bound is below it at every feasible point (weak duality with the residual paid
over the bounds of the variables), the point is feasible, the upper bound is above it at one, and an
empty set is empty (the same bound for the cost `0`, positive). Nothing is assumed of
`linprogFloat` or of the repair.

## Inputs
* `lp` – the program
* `costs` – the hints, exact costs and offsets
* `qs` – what `certifyExact` returns

## Hypotheses
* `h` – `certifyExact` returns `qs`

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
private theorem aux_dualValue_le (lp : LinProg 𝕋) (q : ℕ → ℚ) (y z : Array ℚ) {v : ℚ}
    (h : lp.step_dualValue q y z = some v) {x : Fin lp.n → ℝ}
    (hx : x ∈ lp.Feasible) : -- --- CONCL ---
    (v : ℝ) ≤ ∑ j : Fin lp.n, (q j : ℝ) * x j := by -- --- PROOF ---
  obtain ⟨hle, heq, hb⟩ := hx
  unfold step_dualValue at h
  dsimp only at h
  split_ifs at h with hall
  cases h
  set y' : Fin lp.rowsIneq → ℚ := fun i => max (y.getD i 0) 0
  have hy' : ∀ i, (0 : ℝ) ≤ y' i := fun i => by exact_mod_cast le_max_right _ _
  -- every column's term is at most `rⱼ xⱼ`
  have hterm : ∀ j : Fin lp.n,
      (((lp.step_columnMin (lp.step_residual q y z j) j).getD 0 : ℚ) : ℝ)
        ≤ (lp.step_residual q y z j : ℝ) * x j := by
    intro j
    have hs := List.all_eq_true.mp hall j (List.mem_finRange j)
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hs
    rw [ht, Option.getD_some]
    exact aux_columnMin_le lp ht (hb j).1 (hb j).2
  -- the residual's sum splits into the cost and the rows
  have hsplit : (∑ j : Fin lp.n, (lp.step_residual q y z j : ℝ) * x j)
      = (∑ j : Fin lp.n, (q j : ℝ) * x j) +
      (∑ i : Fin lp.rowsIneq, (y' i : ℝ) *
        ∑ j : Fin lp.n, toReal (lp.ineqAt i j) * x j) +
      ∑ k : Fin lp.rowsEq, ((z.getD k 0 : ℚ) : ℝ) *
        ∑ j : Fin lp.n, toReal (lp.eqAt k j) * x j := by
    -- column by column, then the double sums swapped
    have hj : ∀ j : Fin lp.n, (lp.step_residual q y z j : ℝ) * x j =
        (q j : ℝ) * x j +
          (∑ i : Fin lp.rowsIneq, (y' i : ℝ) * (toReal (lp.ineqAt i j) * x j)) +
          ∑ k : Fin lp.rowsEq, ((z.getD k 0 : ℚ) : ℝ) * (toReal (lp.eqAt k j) * x j) := by
      intro j
      simp only [step_residual, y', Rat.cast_add, Rat.cast_sum, Rat.cast_mul, aux_cast, add_mul,
        Finset.sum_mul, mul_assoc]
    rw [Finset.sum_congr rfl fun j _ => hj j, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_comm (s := Finset.univ (α := Fin lp.n)) (t := Finset.univ (α := Fin lp.rowsIneq)),
      Finset.sum_comm (s := Finset.univ (α := Fin lp.n)) (t := Finset.univ (α := Fin lp.rowsEq))]
    simp only [Finset.mul_sum]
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
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
  rw [← aux_cast]
  exact_mod_cast hq.2

/-- The checked rounding up is at least its value. -/
private theorem aux_le_roundUp {q : ℚ} {v : 𝕋}
    (h : step_roundUpChecked q = some v) : -- --- CONCL ---
    (q : ℝ) ≤ toReal v := by -- --- PROOF ---
  unfold step_roundUpChecked at h
  dsimp only at h
  -- whichever candidate, it is kept only if it is at least `q`
  have hq := List.find?_some h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
  rw [← aux_cast]
  exact_mod_cast hq.2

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
      have hle := aux_dualValue_le lp _ _ _ hv hx
      have hc : (∑ j : Fin lp.n, ((0 : ℚ) : ℝ) * x j) = 0 := by simp
      have hpos : (0 : ℝ) < v := by exact_mod_cast of_decide_eq_true h
      linarith
    · exact absurd h Bool.false_ne_true
  · exact absurd h Bool.false_ne_true

/-- A row of exactly zero coefficients with an offset it cannot reach proves the set empty. -/
private theorem aux_zeroRowEmpty (lp : LinProg 𝕋)
    (h : lp.step_zeroRowEmpty = true) : -- --- CONCL ---
    lp.Feasible = ∅ := by -- --- PROOF ---
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  -- the left-hand side of a row of zeros is `0` at every point
  have hsum : ∀ a : ℕ → 𝕋, ((List.range lp.n).all fun j => decide (ToRat.toRat (a j) = 0)) = true →
      ∑ j : Fin lp.n, toReal (a j) * x j = 0 := by
    intro a ha
    refine Finset.sum_eq_zero fun j _ => ?_
    have h0 := of_decide_eq_true (List.all_eq_true.mp ha j (List.mem_range.mpr j.isLt))
    rw [← aux_cast, h0, Rat.cast_zero, zero_mul]
  unfold step_zeroRowEmpty at h
  dsimp only at h
  rcases (Bool.or_eq_true _ _).mp h with h | h
  · obtain ⟨i, hi, hi'⟩ := List.any_eq_true.mp h
    obtain ⟨hz, hb⟩ := (Bool.and_eq_true _ _).mp hi'
    have hle := hx.1 ⟨i, List.mem_range.mp hi⟩
    rw [hsum _ hz, ← aux_cast] at hle
    exact absurd (of_decide_eq_true hb) (not_lt.mpr (by exact_mod_cast hle))
  · obtain ⟨k, hk, hk'⟩ := List.any_eq_true.mp h
    obtain ⟨hz, hb⟩ := (Bool.and_eq_true _ _).mp hk'
    have heq := hx.2.1 ⟨k, List.mem_range.mp hk⟩
    rw [hsum _ hz, ← aux_cast] at heq
    exact of_decide_eq_true hb (by exact_mod_cast heq.symm)

/-- The certificate of `o + qᵀx` holds, whatever the solver's result: the lower bound is below it
at every feasible point, the point is feasible, and it is at most the upper bound at one. -/
private theorem aux_certifyCost (lp : LinProg 𝕋) (q : ℕ → ℚ) (o : ℚ)
    (r : Option (LinProgResult 𝕋)) {empty : Bool}
    (he : empty = true → lp.Feasible = ∅) : -- --- CONCL ---
    let k := lp.step_certifyCost q o r empty
    (∀ v, k.lower = some v → ∀ x ∈ lp.Feasible,
      toReal v ≤ (o : ℝ) + ∑ j : Fin lp.n, (q j : ℝ) * x j) ∧
    (∀ p, k.point = some p →
      p.size = lp.n ∧ (fun j : Fin lp.n => toReal (p.getD j zero)) ∈ lp.Feasible) ∧
    (∀ u, k.upper = some u → ∃ x ∈ lp.Feasible,
      (o : ℝ) + ∑ j : Fin lp.n, (q j : ℝ) * x j ≤ toReal u) ∧
    (k.empty = true → lp.Feasible = ∅) := by -- --- PROOF ---
  intro k
  -- the certificate with no bound and no point
  have hnone : ∀ k' : LinProgCertificate 𝕋,
      k' = { lower := none, upper := none, point := none, empty } →
      (∀ v, k'.lower = some v → ∀ x ∈ lp.Feasible,
        toReal v ≤ (o : ℝ) + ∑ j : Fin lp.n, (q j : ℝ) * x j) ∧
      (∀ p, k'.point = some p →
        p.size = lp.n ∧ (fun j : Fin lp.n => toReal (p.getD j zero)) ∈ lp.Feasible) ∧
      (∀ u, k'.upper = some u → ∃ x ∈ lp.Feasible,
        (o : ℝ) + ∑ j : Fin lp.n, (q j : ℝ) * x j ≤ toReal u) ∧
      (k'.empty = true → lp.Feasible = ∅) := by
    rintro _ rfl
    exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h), he⟩
  rcases r with _ | r
  · exact hnone _ rfl
  by_cases hopt : r.status = .optimal
  · simp only [k, step_certifyCost, hopt, if_true]
    refine ⟨fun v hv x hx => ?_, fun p hp => ?_, fun u hu => ?_, he⟩
    · -- the lower bound: weak duality, shifted and rounded down
      obtain ⟨w, hw, hv⟩ := Option.bind_eq_some_iff.mp hv
      refine le_trans (aux_roundDown_le hv) ?_
      push_cast
      exact add_le_add le_rfl (aux_dualValue_le lp q _ _ hw hx)
    · -- the point: checked exactly
      by_cases hpt : lp.step_isFeasiblePoint r.x = true
      · simp only [hpt, if_true, Option.some.injEq] at hp
        subst hp
        exact aux_isFeasiblePoint lp hpt
      · simp only [hpt, if_false, reduceCtorEq] at hp
    · -- the upper bound: the point's exact value, rounded up
      by_cases hpt : lp.step_isFeasiblePoint r.x = true
      · simp only [hpt, if_true, Option.bind_some] at hu
        obtain ⟨_, hmem⟩ := aux_isFeasiblePoint lp hpt
        refine ⟨_, hmem, le_trans (le_of_eq ?_) (aux_le_roundUp hu)⟩
        simp only [step_costAt, Rat.cast_add, Rat.cast_sum, Rat.cast_mul, aux_cast]
      · simp only [hpt, if_false, Option.bind_none, reduceCtorEq] at hu
  · simp only [k, step_certifyCost, hopt, if_false]
    exact hnone _ rfl


-- =======================================  MAIN THEOREM  ======================================= --

theorem certifyExact_sound (lp : LinProg 𝕋) (costs : List (Array 𝕋 × (ℕ → ℚ) × ℚ))
    {qs : List ((Array 𝕋 × (ℕ → ℚ) × ℚ) × LinProgCertificate 𝕋)}
    (h : lp.certifyExact costs = .ok qs) : -- --- CONCL ---
    ∀ p ∈ qs, lp.IsAffineCertificate
      (fun x => (p.1.2.2 : ℝ) + ∑ j : Fin lp.n, (p.1.2.1 j : ℝ) * x j) p.2 := by -- --- PROOF ---
  unfold certifyExact at h
  cases hrs : linprogFloat lp (costs.map (·.1)) with
  | error e => simp [hrs] at h
  | ok rs =>
    simp only [hrs, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    subst h
    intro p hp
    obtain ⟨⟨c, k⟩, _, rfl⟩ := List.mem_map.mp hp
    exact aux_certifyCost lp c.2.1 c.2.2 rs[k]?
      fun he => ((Bool.or_eq_true _ _).mp he).elim (aux_zeroRowEmpty lp)
        fun hf => aux_certifyEmpty lp ((Bool.and_eq_true _ _).mp hf).2

end LinProg

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
