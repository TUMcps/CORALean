module

public import CORALean.Global.Float.Instances.Real.Instances
public import CORALean.Specification.STL.Definitions.SatisfiesSamples
public import CORALean.Specification.STL.Operations.TreeModelCheckTraceFloat

@[expose] public section

/-!
# The verdict of the trace check is the semantics on the samples

For a uniformly sampled trace that is long enough for the windows of the formula, the verdict of
`modelCheckTrace` [1] is `true` exactly if the formula holds at the first sample
(`STL.Tree.SatisfiesSamples`). Over `ℝ`: at float scalars the predicates are evaluated with
rounding.

## Inputs
* `tol` – the tolerance of `next`
* `X` – states of the samples
* `t` – times of the samples
* `dt` – time step
* `φ` – formula

## Hypotheses
* `hdt` – the time step is positive
* `ht` – the sampling is uniform, `t k = t 0 + k dt`
* `hc` – the windows that the formula opens at the first sample end within the trace

## Conclusion
* the verdict is `true` iff the formula holds at the first sample

## References

* [1] [H. Roehm, J. Oehlerking, T. Heinz and M. Althoff. "STL Model Checking of Continuous and
      Hybrid Systems". Proceedings of the International Symposium on Automated Technology for
      Verification and Analysis,
      2016.](../../../../../references/2016/roehm-atva-stl-model-checking.md)
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps

variable {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A power by repeated products is the power. -/
private theorem aux_foldl_replicate (a : ℝ) (k : ℕ) (c : ℝ) : -- --- CONCL ---
    (List.replicate k a).foldl (mulUp : ℝ → ℝ → ℝ) c = c * a ^ k := by -- --- PROOF ---
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.foldl_cons, ih, pow_succ']
    change c * a * a ^ k = c * (a * a ^ k)
    ring

/-- Over `ℝ` the evaluation of the trace check is the value of the expression. -/
private theorem aux_eval (x : Fin n → ℝ) (e : STL.Expr ℝ n) : -- --- CONCL ---
    e.step_traceEvalFloat x = e.eval x := by -- --- PROOF ---
  induction e with
  | var i => rfl
  | num c => rfl
  | add a b iha ihb => simp only [STL.Expr.step_traceEvalFloat, STL.Expr.eval, iha, ihb]; rfl
  | sub a b iha ihb =>
    simp only [STL.Expr.step_traceEvalFloat, STL.Expr.eval, iha, ihb]
    exact (sub_eq_add_neg _ _).symm
  | mul a b iha ihb => simp only [STL.Expr.step_traceEvalFloat, STL.Expr.eval, iha, ihb]; rfl
  | pow a k ih =>
    have h1 : (one : ℝ) = 1 := rfl
    simp only [STL.Expr.step_traceEvalFloat, STL.Expr.eval, ih, aux_foldl_replicate, h1, one_mul]
    split_ifs with hk
    · change 1 / a.eval x ^ k.natAbs = a.eval x ^ k
      rw [one_div, ← zpow_natCast, ← zpow_neg]
      congr 1
      omega
    · rw [← zpow_natCast]
      congr 1
      omega

/-- Over `ℝ` the comparisons of the trace check are the relations. -/
private theorem aux_relates (c : STL.Cmp) (a b : ℝ) :
    c.step_traceRelatesFloat a b = true ↔ c.Relates a b := by
  have h : ∀ u v : ℝ, (le u v : Bool) = decide (u ≤ v) := fun _ _ => rfl
  cases c <;> simp [STL.Cmp.step_traceRelatesFloat, STL.Cmp.Relates, h]
  · exact fun h => h.le
  · exact fun h => h.le

/-- Over `ℝ` the tolerance test of the trace check. -/
private theorem aux_within (tol u a : ℝ) : -- --- CONCL ---
    (le a u || STL.step_traceWithinTol tol u a) = true ↔
      a ≤ u ∨ |u - a| ≤ tol ∨ |u - a| ≤ tol * min |u| |a| := by -- --- PROOF ---
  have h : ∀ p q : ℝ, (le p q : Bool) = decide (p ≤ q) := fun _ _ => rfl
  have habs : ∀ v : ℝ, (if (le zero v : Bool) = true then v else neg v) = |v| := by
    intro v
    change (if decide ((0 : ℝ) ≤ v) = true then v else -v) = |v|
    by_cases hv : 0 ≤ v
    · simp [hv, abs_of_nonneg hv]
    · simp [hv, abs_of_neg (not_le.mp hv)]
  -- the difference, the product and the smaller magnitude are the real ones
  have hsub : (addUp u (neg a) : ℝ) = u - a := (sub_eq_add_neg _ _).symm
  have hmul : ∀ p q : ℝ, (mulUp p q : ℝ) = p * q := fun _ _ => rfl
  have hmin : (if (le |a| |u| && !(le |u| |a|) : Bool) = true then |a| else |u|)
      = min |u| |a| := by
    simp only [h, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    split_ifs with hc
    · exact (min_eq_right hc.1).symm
    · rcases le_or_gt |u| |a| with h1 | h1
      · exact (min_eq_left h1).symm
      · exact absurd ⟨h1.le, not_le.mpr h1⟩ hc
  -- the three disjuncts of the test
  unfold STL.step_traceWithinTol
  simp only [habs, hsub, hmul, hmin]
  simp only [h, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro (h1 | ((h2 | h2) | h2))
    · exact Or.inl h1
    · exact Or.inl h2.2
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h2)
  · rintro (h1 | h1 | h1)
    · exact Or.inl h1
    · exact Or.inr (Or.inl (Or.inr h1))
    · exact Or.inr (Or.inr h1)

/-- The first sample that passes the test of `next` is the sample shift. -/
private theorem aux_shift (tol a : ℝ) (m : ℕ) (t : ℕ → ℝ) (k : ℕ)
    (hk : STL.IsSampleShift tol m t a k) : -- --- CONCL ---
    STL.step_traceShift tol m (fun i => t i - t 0) a = k := by -- --- PROOF ---
  have : (List.range m).find? (fun k => le a (t k - t 0)
      || STL.step_traceWithinTol tol (t k - t 0) a) = some k := by
    rw [List.find?_range_eq_some]
    refine ⟨(aux_within _ _ _).mpr hk.2.1, List.mem_range.mpr hk.1, fun l hl => ?_⟩
    rw [Bool.not_eq_true', ← Bool.not_eq_true]
    exact fun h => hk.2.2 l hl ((aux_within _ _ _).mp h)
  simp [STL.step_traceShift, this]

/-- The computed `until` is true iff a witness in the window exists whose left side holds up to
it. -/
private theorem aux_until (m : ℕ) (s : ℕ → ℝ) (a b : ℝ) (lhs rhs : ℕ → Bool)
    (i : ℕ) : -- --- CONCL ---
    STL.step_traceUntil m s a b lhs rhs i = true ↔
      ∃ k, (a ≤ s k ∧ s k ≤ b ∧ i + k < m) ∧ rhs (i + k) = true ∧
        ∀ j ≤ k, lhs (i + j) = true := by -- --- PROOF ---
  have h : ∀ p q : ℝ, (le p q : Bool) = decide (p ≤ q) := fun _ _ => rfl
  unfold STL.step_traceUntil
  split
  -- a first witness: the left side up to it, and no earlier one is skipped
  · rename_i k hk
    obtain ⟨hp, hmem, hfirst⟩ := List.find?_range_eq_some.mp hk
    simp only [h, Bool.and_eq_true, decide_eq_true_eq] at hp
    simp only [List.all_eq_true, List.mem_range, Nat.lt_succ_iff]
    constructor
    · intro hall
      exact ⟨k, ⟨hp.1.1.1, hp.1.1.2, hp.1.2⟩, hp.2, hall⟩
    · rintro ⟨k', ⟨ha, hb, hm⟩, hr, hall⟩ j hj
      refine hall j (hj.trans (not_lt.mp fun hlt => ?_))
      have := hfirst k' hlt
      simp [h, ha, hb, hm, hr] at this
  -- no offset passes the test, so there is no witness
  · rename_i hk
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro k hk' hr
    have := List.find?_eq_none.mp hk k (List.mem_range.mpr (by omega))
    simp [h, hk'.1, hk'.2.1, hk'.2.2, hr] at this

/-- On a uniform trace the computed `until` over values that agree with two predicates up to the
end of the window is the sampled `until` of the predicates. -/
private theorem aux_sampleUntil (m : ℕ) (t : ℕ → ℝ) (dt : ℝ) (hdt : 0 < dt)
    (ht : ∀ k, t k = t 0 + k * dt) (a b : ℝ) (lhs rhs : ℕ → Bool) (P Q : ℕ → Prop) (i : ℕ)
    (hP : ∀ l, i ≤ l → l < m → t l - t i ≤ b → (lhs l = true ↔ P l))
    (hQ : ∀ l, i ≤ l → l < m → t l - t i ≤ b → (rhs l = true ↔ Q l)) : -- --- CONCL ---
    STL.step_traceUntil m (fun k => t k - t 0) a b lhs rhs i = true ↔
      STL.HoldsSampleUntil m t a b P Q i := by -- --- PROOF ---
  have hrel : ∀ k, t (i + k) - t i = t k - t 0 := by
    intro k
    rw [ht (i + k), ht i, ht k]
    push_cast
    ring
  have hmono : ∀ {p q : ℕ}, p ≤ q → t p ≤ t q := by
    intro p q hpq
    rw [ht p, ht q]
    have : (p : ℝ) ≤ q := by exact_mod_cast hpq
    nlinarith
  have hbound : ∀ k, t k - t 0 ≤ b → i + k < m → ∀ j ≤ k,
      i ≤ i + j ∧ i + j < m ∧ t (i + j) - t i ≤ b := by
    intro k hb hm j hj
    refine ⟨by omega, by omega, ?_⟩
    have := hmono (Nat.add_le_add_left hj i)
    have := hrel k
    linarith
  -- an offset of the computed until is a sample of the window, and back
  rw [aux_until]
  constructor
  · rintro ⟨k, ⟨ha, hb, hm⟩, hr, hall⟩
    have hk := hbound k hb hm k le_rfl
    refine ⟨i + k, ⟨by omega, hm, by rw [hrel]; exact ha, by rw [hrel]; exact hb⟩,
      (hQ _ hk.1 hk.2.1 hk.2.2).mp hr, fun l hil hl => ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hil
    have hj := hbound k hb hm j (by omega)
    exact (hP _ hj.1 hj.2.1 hj.2.2).mp (hall j (by omega))
  · rintro ⟨l, ⟨hil, hlm, ha, hb⟩, hq, hall⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hil
    rw [hrel] at ha hb
    have hk := hbound k hb hlm k le_rfl
    refine ⟨k, ⟨ha, hb, hlm⟩, (hQ _ hk.1 hk.2.1 hk.2.2).mpr hq, fun j hj => ?_⟩
    have hj' := hbound k hb hlm j hj
    exact (hP _ hj'.1 hj'.2.1 hj'.2.2).mpr (hall _ (by omega) (by omega))

/-- A covered sample lies in the trace. -/
private theorem aux_lt_of_covered (tol : ℝ) (m : ℕ) (t : ℕ → ℝ) (φ : STL.Tree ℝ ℝ n) (i : ℕ)
    (h : φ.IsCovered tol m t i) : -- --- CONCL ---
    i < m := by -- --- PROOF ---
  induction φ generalizing i with
  | tt => exact h
  | ff => exact h
  | cmp => exact h
  | not φ ih => exact ih i h
  | and φ ψ ih _ => exact ih i h.1
  | or φ ψ ih _ => exact ih i h.1
  | «until» a b φ ψ _ _ => obtain ⟨⟨j, hij, hj, -⟩, -⟩ := h; omega
  | release a b φ ψ _ _ => obtain ⟨⟨j, hij, hj, -⟩, -⟩ := h; omega
  | «finally» a b φ _ => obtain ⟨⟨j, hij, hj, -⟩, -⟩ := h; omega
  | globally a b φ _ => obtain ⟨⟨j, hij, hj, -⟩, -⟩ := h; omega
  | next a φ _ => obtain ⟨k, -, hk, -⟩ := h; omega


/-- On a uniformly sampled trace, the computed value of the formula at a sample whose windows end
within the trace is `true` iff the formula holds there. -/
private theorem aux_values (tol : ℝ) (m : ℕ) (x : ℕ → Fin n → ℝ) (t : ℕ → ℝ)
    (dt : ℝ) (hdt : 0 < dt) (ht : ∀ k, t k = t 0 + k * dt) (φ : STL.Tree ℝ ℝ n) (i : ℕ)
    (hc : φ.IsCovered tol m t i) : -- --- CONCL ---
    (φ.step_traceValuesFloat tol m x (fun k => t k - t 0)).getD i false = true ↔
      φ.SatisfiesSamples tol m x t i := by -- --- PROOF ---
  have get : ∀ (f : Fin m → Bool) (j : ℕ) (h : j < m), (Array.ofFn f).getD j false = f ⟨j, h⟩ := by
    intro f j h
    simp [Array.getD, h]
  -- the constants and the predicates read the sample
  induction φ generalizing i with
  | tt => simp only [STL.Tree.step_traceValuesFloat, get _ i hc, STL.Tree.SatisfiesSamples]
  | ff =>
    simp only [STL.Tree.step_traceValuesFloat, get _ i hc, STL.Tree.SatisfiesSamples,
      Bool.false_eq_true]
  | cmp op e₁ e₂ =>
    simp only [STL.Tree.step_traceValuesFloat, get _ i hc, STL.Tree.SatisfiesSamples, aux_eval,
      aux_relates]
  -- the connectives combine the values of the parts at the same sample
  | not φ ih =>
    have hi := aux_lt_of_covered _ _ _ _ _ hc
    simp only [STL.Tree.step_traceValuesFloat, get _ i hi, STL.Tree.SatisfiesSamples,
      Bool.not_eq_true', ← ih i hc, Bool.not_eq_true]
  -- both operands are covered, so both induction hypotheses apply
  | and φ ψ ih₁ ih₂ =>
    have hi := aux_lt_of_covered _ _ _ _ _ hc.1
    simp only [STL.Tree.step_traceValuesFloat, get _ i hi, STL.Tree.SatisfiesSamples,
      Bool.and_eq_true, ih₁ i hc.1, ih₂ i hc.2]
  | or φ ψ ih₁ ih₂ =>
    have hi := aux_lt_of_covered _ _ _ _ _ hc.1
    simp only [STL.Tree.step_traceValuesFloat, get _ i hi, STL.Tree.SatisfiesSamples,
      Bool.or_eq_true, ih₁ i hc.1, ih₂ i hc.2]
  -- next reads the sample of the shift, which is unique
  | next a φ ih =>
    obtain ⟨k, hk, hik, hc'⟩ := hc
    have hi : i < m := by omega
    simp only [STL.Tree.step_traceValuesFloat, get _ i hi, STL.Tree.SatisfiesSamples,
      aux_shift tol a m t k hk, Bool.and_eq_true, decide_eq_true_eq, ih _ hc']
    constructor
    · exact fun h => ⟨k, hk, h⟩
    · rintro ⟨k', hk', h⟩
      rw [← aux_shift tol a m t k' hk', aux_shift tol a m t k hk] at h
      exact h
  -- until, finally and globally read the samples of the window
  | «until» a b φ ψ ih₁ ih₂ =>
    obtain ⟨⟨j, hij, hj, -⟩, hsub⟩ := hc
    have hi : i < m := by omega
    simp only [STL.Tree.step_traceValuesFloat, get _ i hi, STL.Tree.SatisfiesSamples]
    exact aux_sampleUntil m t dt hdt ht a b _ _ _ _ i
      (fun l h1 h2 h3 => ih₁ l (hsub l h1 h2 h3).1) (fun l h1 h2 h3 => ih₂ l (hsub l h1 h2 h3).2)
  -- finally: the left side of the until is true
  | «finally» a b φ ih =>
    obtain ⟨⟨j, hij, hj, -⟩, hsub⟩ := hc
    have hi : i < m := by omega
    simp only [STL.Tree.step_traceValuesFloat, get _ i hi, STL.Tree.SatisfiesSamples]
    exact aux_sampleUntil m t dt hdt ht a b _ _ _ _ i (fun _ _ _ _ => by simp)
      (fun l h1 h2 h3 => ih l (hsub l h1 h2 h3))
  | globally a b φ ih =>
    obtain ⟨⟨j, hij, hj, -⟩, hsub⟩ := hc
    have hi : i < m := by omega
    simp only [STL.Tree.step_traceValuesFloat, get _ i hi, STL.Tree.SatisfiesSamples,
      Bool.not_eq_true', ← Bool.not_eq_true]
    exact not_congr (aux_sampleUntil m t dt hdt ht a b _ _ _ _ i (fun _ _ _ _ => by simp)
      (fun l h1 h2 h3 => by
        simp only [Bool.not_eq_true', ← Bool.not_eq_true]
        exact not_congr (ih l (hsub l h1 h2 h3))))
  -- release is the dual of until
  | release a b φ ψ ih₁ ih₂ =>
    obtain ⟨⟨j, hij, hj, hbj⟩, hsub⟩ := hc
    have hi : i < m := by omega
    -- the window ends within the trace, so the sample is not zeroed
    have hlast : i < m - ((List.range m).find? fun k => le b (t k - t 0)).getD m := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
      have hk : t (i + k) - t i = t k - t 0 := by
        rw [ht (i + k), ht i, ht k]
        push_cast
        ring
      -- the first sample at the end of the window is at most the covering one
      cases hf : (List.range m).find? fun k => le b (t k - t 0) with
      | none =>
        have := List.find?_eq_none.mp hf k (List.mem_range.mpr (by omega))
        exact absurd (decide_eq_true (hk ▸ hbj)) this
      | some e =>
        obtain ⟨-, -, hfirst⟩ := List.find?_range_eq_some.mp hf
        have : e ≤ k := by
          refine not_lt.mp fun hlt => ?_
          have h1 := hfirst k hlt
          have h2 : (le b (t k - t 0) : Bool) = true := decide_eq_true (hk ▸ hbj)
          rw [h2] at h1
          exact Bool.noConfusion h1
        rw [Option.getD_some]
        omega
    -- what is left is the dual of the sampled until
    simp only [STL.Tree.step_traceValuesFloat, get _ i hi, STL.Tree.SatisfiesSamples,
      Bool.and_eq_true, decide_eq_true_eq, hlast, and_true, Bool.not_eq_true', ← Bool.not_eq_true]
    exact not_congr (aux_sampleUntil m t dt hdt ht a b _ _ _ _ i
      (fun l h1 h2 h3 => by
        simp only [Bool.not_eq_true', ← Bool.not_eq_true]
        exact not_congr (ih₁ l (hsub l h1 h2 h3).1))
      (fun l h1 h2 h3 => by
        simp only [Bool.not_eq_true', ← Bool.not_eq_true]
        exact not_congr (ih₂ l (hsub l h1 h2 h3).2)))


-- =======================================  MAIN THEOREM  ======================================= --

/-- The verdict of `modelCheckTrace` on a uniformly sampled trace long enough for the formula is
`true` iff the formula holds at the first sample. -/
theorem STL.Tree.modelCheckTraceFloat_iff (tol : ℝ) (X : Array (Fin n → ℝ)) (t : Array ℝ)
    (dt : ℝ) (hdt : 0 < dt) (ht : ∀ k, t.getD k 0 = t.getD 0 0 + k * dt)
    (φ : STL.Tree ℝ ℝ n) (hc : φ.IsCovered tol X.size (fun k => t.getD k 0) 0) : -- --- CONCL ---
    φ.modelCheckTraceFloat tol X t = true ↔
      φ.SatisfiesSamples tol X.size (fun i => X.getD i fun _ => 0)
        (fun k => t.getD k 0) 0 := by -- --- PROOF ---
  have h : (fun i => addUp (t.getD i zero) (neg (t.getD 0 zero)))
      = fun k => t.getD k 0 - t.getD 0 0 := by
    funext i
    exact (sub_eq_add_neg _ _).symm
  unfold STL.Tree.modelCheckTraceFloat
  rw [h]
  exact aux_values tol X.size (fun i => X.getD i fun _ => 0) (fun k => t.getD k 0)
    dt hdt ht φ 0 hc

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
