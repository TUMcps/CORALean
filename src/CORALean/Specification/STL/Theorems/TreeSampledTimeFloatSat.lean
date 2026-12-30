module

public import CORALean.Specification.STL.Definitions.TreeIsRewritable
public import CORALean.Specification.STL.Definitions.TreeHasBoundsIn
public import CORALean.Specification.STL.Definitions.TreeWellFormed
public import CORALean.Specification.STL.Operations.TreeSampledTimeFloat
public import CORALean.Specification.STL.Operations.TreeToReal
public import CORALean.Specification.STL.Theorems.Basic
public import CORALean.Specification.STL.Theorems.ShiftShift
public import CORALean.Specification.STL.Theorems.ShiftZero
public import CORALean.Specification.STL.Theorems.TreeScaleTimeFloatSatSteps
public import CORALean.Specification.STL.Theorems.TreeSatEliminateTrueFalse
public import CORALean.Specification.STL.Theorems.TreeEliminateTrueFalseToReal

@[expose] public section

/-!
# A trace that satisfies the formula in sampled time satisfies the formula

CORA.cpp's `sampled_time` counts the windows of a formula in steps of `dt` and
rewrites it into `next` and the windows `[0, 1]` of one step ([1, Lemma 4], [1, Table 1]). The trace
in steps is the trace read at `s dt`. It is an implication in one direction, with the closed
windows of `STL.Tree.Satisfies` at dense time, and the result is well formed.

## Inputs
* `tol` – the tolerance of a whole number of steps
* `dt` – time step
* `nnf` – whether to take the negation normal form first
* `fuel` – the most rewriting steps
* `N` – the largest number of steps
* `φ` – formula
* `ψ` – formula in sampled time
* `ξ` – trace

## Hypotheses
* `hdt` – the time step is positive
* `hx` – the step counting of every bound is exact
* `hb` – every bound lies between `0` and `N` steps
* `hN` – one step fits
* `htime` – a whole number of at most `N` steps is stored exactly
* `hdec` – a whole number of steps less one is computed exactly
* `hrw` – in steps, the windows are whole and non-empty

## Conclusion
* where the computation returns `ψ` and the trace in steps satisfies it: `ψ` is well formed and
  the trace satisfies `φ`

## References

* [1] [H. Roehm, J. Oehlerking, T. Heinz and M. Althoff. "STL Model Checking of Continuous and
      Hybrid Systems". Proceedings of the International Symposium on Automated Technology for
      Verification and Analysis,
      2016.](../../../../../references/2016/roehm-atva-stl-model-checking.md)
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   30-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps SoundFloatArithmetic
open scoped NNReal

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ExactLe 𝕋] [ToRat 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-! The rules, on the truth values `p t` and `q t` of the operands `t` steps from now. -/

/-- `U[0, b]`: now, or in the first step, or from the next step on. -/
private theorem aux_until_zero {p q : ℝ≥0 → Prop} {b : ℝ≥0} (hb : 1 ≤ b)
    (h : q 0 ∨ (p 0 ∧ (∀ s ≤ 1, p s) ∧
      ((∃ s ≤ 1, q s) ∨ ∃ t ≤ b - 1, q (t + 1) ∧ ∀ t' < t, p (t' + 1)))) : -- --- CONCL ---
    ∃ t ≤ b, q t ∧ ∀ t' < t, p t' := by -- --- PROOF ---
  rcases h with h | ⟨-, hp, ⟨s, hs, hq⟩ | ⟨t, ht, hq, hp'⟩⟩
  · exact ⟨0, zero_le, h, fun t' ht' => absurd ht' not_lt_zero⟩
  · exact ⟨s, hs.trans hb, hq, fun t' ht' => hp _ (ht'.le.trans hs)⟩
  · refine ⟨t + 1, (le_tsub_iff_right hb).1 ht, hq, fun t' ht' => ?_⟩
    rcases le_total t' 1 with h1 | h1
    · exact hp _ h1
    · have := hp' (t' - 1) (by rw [tsub_lt_iff_right h1]; exact ht')
      rwa [tsub_add_cancel_of_le h1] at this

/-- `U[a, b]` with `a ≥ 1`: over the first step `p`, then one step later. -/
private theorem aux_until_succ {p q : ℝ≥0 → Prop} {a b : ℝ≥0} (_ : 1 ≤ a) (hb : 1 ≤ b)
    (hp : ∀ s ≤ 1, p s)
    (h : ∃ t, a - 1 ≤ t ∧ t ≤ b - 1 ∧ q (t + 1) ∧ ∀ t' < t, p (t' + 1)) : -- --- CONCL ---
    ∃ t, a ≤ t ∧ t ≤ b ∧ q t ∧ ∀ t' < t, p t' := by -- --- PROOF ---
  obtain ⟨t, h1, h2, hq, hp'⟩ := h
  refine ⟨t + 1, tsub_le_iff_right.1 h1, (le_tsub_iff_right hb).1 h2, hq, fun t' ht' => ?_⟩
  rcases le_total t' 1 with h3 | h3
  · exact hp _ h3
  · have := hp' (t' - 1) (by rw [tsub_lt_iff_right h3]; exact ht')
    rwa [tsub_add_cancel_of_le h3] at this

/-- `R[0, b]`: now `q`, and `p` now or `q` over the first step and the rest later. -/
private theorem aux_release_zero {p q : ℝ≥0 → Prop} {b : ℝ≥0}
    (h0 : q 0) (h : p 0 ∨ ((∀ s ≤ 1, q s) ∧ ((∃ s ≤ 1, p s) ∨
      ∀ t ≤ b - 1, q (t + 1) ∨ ∃ i < t, p (i + 1)))) : -- --- CONCL ---
    ∀ t ≤ b, q t ∨ ∃ i < t, p i := by -- --- PROOF ---
  intro t ht
  rcases eq_or_ne t 0 with rfl | ht0
  · exact Or.inl h0
  have htpos : 0 < t := pos_iff_ne_zero.2 ht0
  rcases h with h | ⟨hq, h⟩
  · exact Or.inr ⟨0, htpos, h⟩
  rcases le_or_gt t 1 with h1 | h1
  · exact Or.inl (hq _ h1)
  rcases h with ⟨s, hs, hp⟩ | h
  · exact Or.inr ⟨s, hs.trans_lt h1, hp⟩
  rcases h (t - 1) (tsub_le_tsub_right ht 1) with h' | ⟨i, hi, hp⟩
  · exact Or.inl (by rwa [tsub_add_cancel_of_le h1.le] at h')
  · exact Or.inr ⟨i + 1, lt_tsub_iff_right.1 hi, hp⟩

/-- `false R[a, b]` with `a ≥ 1`: one step later. -/
private theorem aux_release_succ {q : ℝ≥0 → Prop} {a b : ℝ≥0} (ha : 1 ≤ a)
    (h : ∀ t, a - 1 ≤ t → t ≤ b - 1 → q (t + 1)) :
    ∀ t, a ≤ t → t ≤ b → q t := by
  intro t h1 h2
  have h3 := ha.trans h1
  have := h (t - 1) (tsub_le_tsub_right h1 1) (tsub_le_tsub_right h2 1)
  rwa [tsub_add_cancel_of_le h3] at this

/-- `R[a, b]` with `a ≥ 1`: `p` now, `p` within the first step if the window starts later, or the
release one step later. -/
private theorem aux_release_late {p q : ℝ≥0 → Prop} {a b : ℝ≥0} (ha : 1 ≤ a)
    (h : p 0 ∨ (1 < a ∧ ∃ s ≤ 1, p s) ∨
      ∀ t, a - 1 ≤ t → t ≤ b - 1 → q (t + 1) ∨ ∃ i < t, p (i + 1)) : -- --- CONCL ---
    ∀ t, a ≤ t → t ≤ b → q t ∨ ∃ i < t, p i := by -- --- PROOF ---
  intro t h1 h2
  have ht := ha.trans h1
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  rcases h with h | ⟨ha1, s, hs, hp⟩ | h
  · exact Or.inr ⟨0, ht0, h⟩
  · exact Or.inr ⟨s, hs.trans_lt (ha1.trans_le h1), hp⟩
  rcases h (t - 1) (tsub_le_tsub_right h1 1) (tsub_le_tsub_right h2 1) with h' | ⟨i, hi, hp⟩
  · exact Or.inl (by rwa [tsub_add_cancel_of_le ht] at h')
  · exact Or.inr ⟨i + 1, lt_tsub_iff_right.1 hi, hp⟩

/-- `q` on `[1, b]` or `p` before, at every offset `s ≤ 1`, from the release of one step later. -/
private theorem aux_release_window {p q : ℝ≥0 → Prop} {b : ℝ≥0} (_ : 1 ≤ b)
    (hq : ∀ s ≤ 1, q s)
    (h : ∀ σ ≤ 1, ∀ u ≤ b - 1, q (u + (σ + 1)) ∨ ∃ i < u, p (i + (σ + 1)))
    (s : ℝ≥0) (hs : s ≤ 1) (t : ℝ≥0) (ht : t ≤ b) : -- --- CONCL ---
    q (s + t) ∨ ∃ i < t, p (s + i) := by -- --- PROOF ---
  rcases le_or_gt (s + t) 1 with h1 | h1
  · exact Or.inl (hq _ h1)
  -- the release read at `σ = min s (s + t - 1)`, `u` steps after it
  set σ := min s (s + t - 1) with hσ
  have hσs : σ ≤ s := min_le_left _ _
  have hσ1 : σ + 1 ≤ s + t := by
    rw [← le_tsub_iff_right h1.le]
    exact min_le_right _ _
  -- `u` steps lie in the window of the later release
  set u := s + t - (σ + 1) with hu
  have hsum : u + (σ + 1) = s + t := tsub_add_cancel_of_le hσ1
  have hub : u ≤ b - 1 := by
    rcases le_total s (s + t - 1) with hm | hm
    · rw [hu, hσ, min_eq_left hm, add_tsub_add_eq_tsub_left]
      exact tsub_le_tsub_right ht 1
    · rw [hu, hσ, min_eq_right hm, tsub_add_cancel_of_le h1.le, tsub_self]
      exact zero_le
  -- `q` there, or `p` before, which is before `s + t` too
  rcases h σ (hσs.trans hs) u hub with h' | ⟨i, hi, hp⟩
  · exact Or.inl (hsum ▸ h')
  · have hlo : s ≤ i + (σ + 1) := by
      refine le_trans ?_ le_add_self
      rcases le_total s (s + t - 1) with hm | hm
      · rw [hσ, min_eq_left hm]
        exact le_self_add
      · rw [hσ, min_eq_right hm, tsub_add_cancel_of_le h1.le]
        exact le_self_add
    refine Or.inr ⟨i + (σ + 1) - s, ?_, ?_⟩
    · rw [tsub_lt_iff_left hlo, ← hsum]
      exact (add_lt_add_iff_right _).2 hi
    · rwa [add_tsub_cancel_of_le hlo]


/-! The numbers of the windows. -/

omit [ExactLe 𝕋] [ToRat 𝕋] in
/-- A count of steps as a time. -/
private theorem aux_nn {a : 𝕋} {k : ℕ} (h : toReal a = k) :
    Real.toNNReal (toReal a) = (k : ℝ≥0) := by
  rw [h, Real.toNNReal_natCast]

omit [ExactLe 𝕋] [ToRat 𝕋] in
/-- Zero as a time. -/
private theorem aux_nn_zero : Real.toNNReal (toReal (zero : 𝕋)) = 0 := by
  rw [toReal_zero, Real.toNNReal_zero]

omit [ExactLe 𝕋] [ToRat 𝕋] in
/-- One as a time. -/
private theorem aux_nn_one : Real.toNNReal (toReal (one : 𝕋)) = 1 := by
  rw [toReal_one, Real.toNNReal_one]


/-! The formulas. -/

/-- The traces that satisfy a formula over the float scalar. -/
private def aux_sat (φ : STL.Tree 𝕋 𝕋 n) (ξ : ℝ≥0 → Fin n → ℝ) : Prop := φ.toReal.Satisfies ξ

/-- `φ` is rewritable and implies `χ`. -/
private structure aux_Good (N : ℕ) (φ χ : STL.Tree 𝕋 𝕋 n) : Prop where
  rewritable : φ.IsRewritable N
  imp : ∀ ξ, aux_sat φ ξ → aux_sat χ ξ

omit [ExactLe 𝕋] [ToRat 𝕋] in
/-- The window `[0, 1]` of one step fits. -/
private theorem aux_step_window {N : ℕ} (hN : 1 ≤ N) : STL.IsStepWindow N (zero : 𝕋) one :=
  ⟨⟨0, Nat.zero_le _, by simpa using toReal_zero⟩, ⟨1, hN, by simpa using toReal_one⟩,
    by rw [toReal_zero, toReal_one]; exact zero_le_one⟩

omit [ExactLe 𝕋] [ToRat 𝕋] in
/-- `next` over one step. -/
private theorem aux_sat_X (φ : STL.Tree 𝕋 𝕋 n) (ξ : ℝ≥0 → Fin n → ℝ) :
    aux_sat (.next one φ) ξ ↔ aux_sat φ (Time.shift ξ 1) := by
  change aux_sat φ (Time.shift ξ (Real.toNNReal (toReal (one : 𝕋)))) ↔ _
  rw [aux_nn_one]

omit [ExactLe 𝕋] [ToRat 𝕋] in
/-- `finally` over any window. -/
private theorem aux_sat_F' (a b : 𝕋) (φ : STL.Tree 𝕋 𝕋 n) (ξ : ℝ≥0 → Fin n → ℝ) :
    aux_sat (.finally a b φ) ξ ↔ ∃ t, Real.toNNReal (toReal a) ≤ t ∧
      t ≤ Real.toNNReal (toReal b) ∧ aux_sat φ (Time.shift ξ t) :=
  ⟨fun ⟨t, h1, h2, h3, _⟩ => ⟨t, h1, h2, h3⟩,
    fun ⟨t, h1, h2, h3⟩ => ⟨t, h1, h2, h3, fun _ _ => trivial⟩⟩

omit [ExactLe 𝕋] [ToRat 𝕋] in
/-- `globally` over any window. -/
private theorem aux_sat_G' (a b : 𝕋) (φ : STL.Tree 𝕋 𝕋 n) (ξ : ℝ≥0 → Fin n → ℝ) :
    aux_sat (.globally a b φ) ξ ↔ ∀ t, Real.toNNReal (toReal a) ≤ t →
      t ≤ Real.toNNReal (toReal b) → aux_sat φ (Time.shift ξ t) :=
  ⟨fun h t h1 h2 => by_contra fun h3 => h ⟨t, h1, h2, h3, fun _ _ => trivial⟩,
    fun h ⟨t, h1, h2, h3, _⟩ => h3 (h t h1 h2)⟩

omit [ExactLe 𝕋] [ToRat 𝕋] in
/-- `finally` over one step. -/
private theorem aux_sat_F (φ : STL.Tree 𝕋 𝕋 n) (ξ : ℝ≥0 → Fin n → ℝ) :
    aux_sat (.finally zero one φ) ξ ↔ ∃ t ≤ 1, aux_sat φ (Time.shift ξ t) := by
  simp only [aux_sat_F', aux_nn_zero, aux_nn_one, zero_le, true_and]

omit [ExactLe 𝕋] [ToRat 𝕋] in
/-- `globally` over one step. -/
private theorem aux_sat_G (φ : STL.Tree 𝕋 𝕋 n) (ξ : ℝ≥0 → Fin n → ℝ) :
    aux_sat (.globally zero one φ) ξ ↔ ∀ t ≤ 1, aux_sat φ (Time.shift ξ t) := by
  simp only [aux_sat_G', aux_nn_zero, aux_nn_one, zero_le, true_implies]

omit [ExactLe 𝕋] [ToRat 𝕋] in
/-- `until`. -/
private theorem aux_sat_U (a b : 𝕋) (φ ψ : STL.Tree 𝕋 𝕋 n) (ξ : ℝ≥0 → Fin n → ℝ) :
    aux_sat (.until a b φ ψ) ξ ↔ ∃ t, Real.toNNReal (toReal a) ≤ t ∧
      t ≤ Real.toNNReal (toReal b) ∧ aux_sat ψ (Time.shift ξ t) ∧
      ∀ t' < t, aux_sat φ (Time.shift ξ t') := Iff.rfl

omit [ExactLe 𝕋] [ToRat 𝕋] in
/-- `release`. -/
private theorem aux_sat_R (a b : 𝕋) (φ ψ : STL.Tree 𝕋 𝕋 n) (ξ : ℝ≥0 → Fin n → ℝ) : -- --- CONCL ---
    aux_sat (.release a b φ ψ) ξ ↔ ∀ t, Real.toNNReal (toReal a) ≤ t →
      t ≤ Real.toNNReal (toReal b) →
      aux_sat ψ (Time.shift ξ t) ∨ ∃ i < t, aux_sat φ (Time.shift ξ i) := by -- --- PROOF ---
  constructor
  · intro h t h1 h2
    by_contra hno
    rw [not_or, not_exists] at hno
    exact h ⟨t, h1, h2, hno.1, fun i hi hs => hno.2 i ⟨hi, hs⟩⟩
  · rintro h ⟨t, h1, h2, h3, h4⟩
    rcases h t h1 h2 with h' | ⟨i, hi, hp⟩
    · exact h3 h'
    · exact h4 i hi hp

omit [ExactLe 𝕋] [ToRat 𝕋] in
/-- `release` with `false` as first operand is `globally`. -/
private theorem aux_sat_R_ff (a b : 𝕋) (φ : STL.Tree 𝕋 𝕋 n) (ξ : ℝ≥0 → Fin n → ℝ) :
    aux_sat (.release a b .ff φ) ξ ↔ aux_sat (.globally a b φ) ξ := by
  rw [aux_sat_R, aux_sat_G']
  have hff : ∀ ζ, ¬ aux_sat (.ff : STL.Tree 𝕋 𝕋 n) ζ := fun _ h => h
  simp [hff]

omit [ExactLe 𝕋] [ToRat 𝕋] in
/-- A count less one, or `0`, is a count. -/
private theorem aux_dec {N : ℕ} (hdec : ∀ (a : 𝕋) (k : ℕ), k ≤ N → toReal a = k →
    toReal (addUp a (neg one)) = (k : ℝ) - 1) {a : 𝕋} {k : ℕ} (hk : k ≤ N)
    (ha : toReal a = k) : -- --- CONCL ---
    toReal (maximum (addUp a (neg one)) zero) = ((k - 1 : ℕ) : ℝ) ∧
      (1 ≤ k → toReal (addUp a (neg one)) = ((k - 1 : ℕ) : ℝ)) := by -- --- PROOF ---
  have h := hdec a k hk ha
  constructor
  · rw [toReal_maximum, h, toReal_zero]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · norm_num
    · rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hk0.ne'), Nat.cast_one, max_eq_left]
      have : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk0.ne'
      linarith
  · intro h1
    rw [h, Nat.cast_sub h1, Nat.cast_one]

omit [ExactLe 𝕋] [ToRat 𝕋] in
/-- The window `[c, d]` of whole steps one step shorter. -/
private theorem aux_dec_window {N : ℕ} (hdec : ∀ (a : 𝕋) (k : ℕ), k ≤ N →
    SoundFloatArithmetic.toReal a = k →
    SoundFloatArithmetic.toReal (addUp a (neg one)) = (k : ℝ) - 1) {c d : 𝕋} {k m : ℕ}
    (hk : k ≤ N) (hm : m ≤ N) (hc : SoundFloatArithmetic.toReal c = k)
    (hd : SoundFloatArithmetic.toReal d = m) (hkm : k ≤ m) (hm1 : 1 ≤ m) : -- --- CONCL ---
    STL.IsStepWindow N (maximum (addUp c (neg one)) zero) (addUp d (neg one)) ∧
      SoundFloatArithmetic.toReal (maximum (addUp c (neg one)) zero) = ((k - 1 : ℕ) : ℝ) ∧
      SoundFloatArithmetic.toReal (addUp d (neg one)) = ((m - 1 : ℕ) : ℝ) := by -- --- PROOF ---
  have hdd := (aux_dec hdec hm hd).2 hm1
  have hdc := (aux_dec hdec hk hc).1
  exact ⟨⟨⟨k - 1, (Nat.sub_le _ _).trans hk, hdc⟩, ⟨m - 1, (Nat.sub_le _ _).trans hm, hdd⟩,
    by rw [hdc, hdd]; exact_mod_cast Nat.sub_le_sub_right hkm 1⟩, hdc, hdd⟩

/-- The `release` of one step later that the rules under `finally` and `globally` look into. -/
private def aux_later (c d : 𝕋) (p1 p2 : STL.Tree 𝕋 𝕋 n) : STL.Tree 𝕋 𝕋 n :=
  .release (maximum (addUp c (neg one)) zero) (addUp d (neg one)) p1 p2

/-- From `U` one step later to `U` now, at an offset `σ` of at most one step. -/
private theorem aux_until_shift {p q : ℝ≥0 → Prop} {a b a' σ : ℝ≥0} (hσ : σ ≤ 1)
    (ha : a - 1 ≤ a') (hb : 1 ≤ b) (hp₀ : ∀ s ≤ 1, p s) (hp₁ : ∀ s ≤ 1, p (s + 1))
    (h : ∃ u, a' ≤ u ∧ u ≤ b - 1 ∧ q (u + (σ + 1)) ∧ ∀ u' < u, p (u' + (σ + 1))) : -- --- CONCL ---
    ∃ t, a ≤ t ∧ t ≤ b ∧ q (t + σ) ∧ ∀ t' < t, p (t' + σ) := by -- --- PROOF ---
  obtain ⟨u, h1, h2, hq, hp⟩ := h
  have he : u + 1 + σ = u + (σ + 1) := by ring
  refine ⟨u + 1, tsub_le_iff_right.1 (ha.trans h1), (le_tsub_iff_right hb).1 h2,
    by rw [he]; exact hq, fun t' ht' => ?_⟩
  -- below the first step, in the second, or in the range of the later until
  rcases le_total (t' + σ) 1 with h3 | h3
  · exact hp₀ _ h3
  rcases le_total (t' + σ) (σ + 1) with h4 | h4
  · have := hp₁ (t' + σ - 1) (by rw [tsub_le_iff_right]; exact h4.trans (add_le_add hσ le_rfl))
    rwa [tsub_add_cancel_of_le h3] at this
  · have := hp (t' + σ - (σ + 1)) (by
      rw [tsub_lt_iff_right h4, ← he]; exact (add_lt_add_iff_right σ).2 ht')
    rwa [tsub_add_cancel_of_le h4] at this


omit [ToRat 𝕋] in
set_option maxHeartbeats 400000 in -- one induction over every rule of the rewriting
/-- A trace that satisfies the rewritten formula satisfies the formula. -/
private theorem aux_sat_rewrite (N : ℕ) (hN : 1 ≤ N)
    (hdec : ∀ (a : 𝕋) (k : ℕ), k ≤ N → SoundFloatArithmetic.toReal a = k →
      SoundFloatArithmetic.toReal (addUp a (neg one)) = (k : ℝ) - 1)
    (fuel : ℕ) (φ ψ : STL.Tree 𝕋 𝕋 n)
    (h : STL.Tree.step_sampledRewriteFloat fuel φ = some ψ)
    (hφ : φ.IsRewritable N) : -- --- CONCL ---
    ψ.IsRewritable N ∧ ∀ ξ, ψ.toReal.Satisfies ξ → φ.toReal.Satisfies ξ := by -- --- PROOF ---
  suffices H : aux_Good N ψ φ from ⟨H.rewritable, H.imp⟩
  induction fuel generalizing φ ψ with
  | zero => simp [STL.Tree.step_sampledRewriteFloat] at h
  | succ fuel ih => ?_
  -- a rewriting of a formula that implies `χ` implies `χ`
  have step : ∀ {E ψ χ : STL.Tree 𝕋 𝕋 n}, STL.Tree.step_sampledRewriteFloat fuel E = some ψ →
      aux_Good N E χ → aux_Good N ψ χ := by
    intro E ψ χ hE H
    have h' := ih E ψ hE H.rewritable
    exact ⟨h'.rewritable, fun ξ hs => H.imp ξ (h'.imp ξ hs)⟩
  -- a formula implies itself
  have self : ∀ {χ : STL.Tree 𝕋 𝕋 n}, χ.IsRewritable N → aux_Good N χ χ :=
    fun hχ => ⟨hχ, fun _ h => h⟩
  have w01 : STL.IsStepWindow N (zero : 𝕋) one := aux_step_window hN
  -- the two tests of the rewriting on numbers
  have hzero : ∀ a : 𝕋, (ExactLe.le a zero && ExactLe.le zero a) = true ↔
      SoundFloatArithmetic.toReal a = 0 := by
    intro a
    rw [Bool.and_eq_true, ExactLe.le_iff, ExactLe.le_iff, toReal_zero]
    exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩
  have hstep : ∀ a b : 𝕋, ((ExactLe.le a zero && ExactLe.le zero a)
      && (ExactLe.le b one && ExactLe.le one b)) = true ↔
      SoundFloatArithmetic.toReal a = 0 ∧ SoundFloatArithmetic.toReal b = 1 := by
    intro a b
    rw [Bool.and_eq_true, hzero, Bool.and_eq_true, ExactLe.le_iff, ExactLe.le_iff, toReal_one]
    exact and_congr_right fun _ => ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩
  -- without a temporal operator the formula is returned
  by_cases htemp : (!φ.temporal) = true
  · have : STL.Tree.step_sampledRewriteFloat (fuel + 1) φ = some φ := by
      rw [STL.Tree.step_sampledRewriteFloat.eq_def]
      simp only [if_pos htemp]
    exact Option.some.inj (this.symm.trans h) ▸ self hφ
  cases φ with
  | tt | ff | cmp => simp [STL.Tree.temporal] at htemp
  | not =>
    rw [STL.Tree.step_sampledRewriteFloat.eq_def] at h
    simp only [if_neg htemp] at h
    exact absurd h (by simp)
  -- until: the windows `[0, 0]`, `[0, b]` and `[a, b]`
  | «until» a b p1 p2 =>
    rw [STL.Tree.step_sampledRewriteFloat.eq_def] at h
    simp only [if_neg htemp] at h
    obtain ⟨⟨⟨ka, hka, ha⟩, ⟨kb, hkb, hb⟩, hab⟩, h1, h2⟩ := hφ
    have hab' : ka ≤ kb := by rw [ha, hb] at hab; exact_mod_cast hab
    -- the bounds are counts, so the tests on them decide the case
    try dsimp only at h
    split_ifs at h with hz ha0
    · -- the window `[0, 0]`
      rw [Bool.and_eq_true, hzero, hzero] at hz
      refine step h ⟨h2, fun ξ hs => (aux_sat_U ..).2 ⟨0, ?_, zero_le, ?_, ?_⟩⟩
      · rw [hz.1, Real.toNNReal_zero]
      · rwa [Time.shift_zero]
      · exact fun t' ht' => absurd ht' not_lt_zero
    · -- the window starts at `0`
      rw [hzero] at ha0
      have hka0 : ka = 0 := by exact_mod_cast ha.symm.trans ha0
      have hkb1 : 1 ≤ kb := by
        refine Nat.one_le_iff_ne_zero.2 fun hc => hz ?_
        rw [Bool.and_eq_true, hzero, hzero]
        exact ⟨ha0, by rw [hb, hc, Nat.cast_zero]⟩
      have hd := (aux_dec hdec hkb hb).2 hkb1
      have w : STL.IsStepWindow N (zero : 𝕋) (addUp b (neg one)) :=
        ⟨w01.1, ⟨kb - 1, (Nat.sub_le _ _).trans hkb, hd⟩,
          by rw [toReal_zero, hd]; exact Nat.cast_nonneg _⟩
      refine step h ⟨⟨h2, ⟨h1, w01, h1⟩, ⟨w01, h2⟩, w, h1, h2⟩, fun ξ hs => ?_⟩
      have hs' : aux_sat p2 ξ ∨ ((aux_sat p1 ξ ∧ aux_sat (.globally zero one p1) ξ) ∧
          (aux_sat (.finally zero one p2) ξ ∨
            aux_sat (.next one (.until zero (addUp b (neg one)) p1 p2)) ξ)) := hs
      -- read the emitted formula at the step times
      simp only [aux_sat_G, aux_sat_F, aux_sat_X, aux_sat_U, Time.shift_shift, aux_nn_zero,
        aux_nn hd, Nat.cast_tsub, Nat.cast_one, zero_le, true_and] at hs'
      rw [show ξ = Time.shift ξ 0 from (Time.shift_zero ξ).symm] at hs'
      simp only [Time.shift_shift, add_zero] at hs'
      have := aux_until_zero (p := fun t => aux_sat p1 (Time.shift ξ t))
        (q := fun t => aux_sat p2 (Time.shift ξ t)) (b := (kb : ℝ≥0))
        (by exact_mod_cast hkb1) (by
          rcases hs' with h | ⟨⟨hp0, hp⟩, h⟩
          · exact Or.inl h
          · exact Or.inr ⟨hp0, hp, h⟩)
      obtain ⟨t, ht, hq, hp⟩ := this
      refine (aux_sat_U ..).2 ⟨t, ?_, ?_, hq, hp⟩
      · rw [ha0, Real.toNNReal_zero]; exact zero_le
      · rwa [aux_nn hb]
    · -- the window starts later
      rw [hzero] at ha0
      have hka1 : 1 ≤ ka := Nat.one_le_iff_ne_zero.2 fun hc => ha0 (by rw [ha, hc, Nat.cast_zero])
      have hkb1 : 1 ≤ kb := hka1.trans hab'
      have hda := (aux_dec hdec hka ha).2 hka1
      have hdb := (aux_dec hdec hkb hb).2 hkb1
      have w : STL.IsStepWindow N (addUp a (neg one)) (addUp b (neg one)) :=
        ⟨⟨ka - 1, (Nat.sub_le _ _).trans hka, hda⟩, ⟨kb - 1, (Nat.sub_le _ _).trans hkb, hdb⟩,
          by rw [hda, hdb]; exact_mod_cast Nat.sub_le_sub_right hab' 1⟩
      refine step h ⟨⟨⟨h1, w01, h1⟩, w, h1, h2⟩, fun ξ hs => ?_⟩
      have hs' : (aux_sat p1 ξ ∧ aux_sat (.globally zero one p1) ξ) ∧
          aux_sat (.next one (.until (addUp a (neg one)) (addUp b (neg one)) p1 p2)) ξ := hs
      simp only [aux_sat_G, aux_sat_X, aux_sat_U, Time.shift_shift, aux_nn hda, aux_nn hdb,
        Nat.cast_tsub, Nat.cast_one] at hs'
      refine (aux_sat_U ..).2 ?_
      rw [aux_nn ha, aux_nn hb]
      exact aux_until_succ (p := fun t => aux_sat p1 (Time.shift ξ t))
        (q := fun t => aux_sat p2 (Time.shift ξ t)) (by exact_mod_cast hka1)
        (by exact_mod_cast hkb1) hs'.1.2 hs'.2
  -- release: the windows `[0, 0]`, `[0, b]` and `[a, b]`
  | release a b p1 p2 =>
    rw [STL.Tree.step_sampledRewriteFloat.eq_def] at h
    simp only [if_neg htemp] at h
    obtain ⟨⟨⟨ka, hka, ha⟩, ⟨kb, hkb, hb⟩, hab⟩, h1, h2⟩ := hφ
    have hab' : ka ≤ kb := by rw [ha, hb] at hab; exact_mod_cast hab
    try dsimp only at h
    split at h
    next hz =>
      rw [Bool.and_eq_true, hzero, hzero] at hz
      refine step h ⟨h2, fun ξ hs => (aux_sat_R ..).2 fun t _ ht => Or.inl ?_⟩
      rw [hz.2, Real.toNNReal_zero] at ht
      rwa [nonpos_iff_eq_zero.1 ht, Time.shift_zero]
    rename_i hz
    split at h
    next ha0 =>
      rw [hzero] at ha0
      have hkb1 : 1 ≤ kb := by
        refine Nat.one_le_iff_ne_zero.2 fun hc => hz ?_
        rw [Bool.and_eq_true, hzero, hzero]
        exact ⟨ha0, by rw [hb, hc, Nat.cast_zero]⟩
      -- `b ≥ 1`, so `b - 1` is a window of the same kind
      have hd := (aux_dec hdec hkb hb).2 hkb1
      have w : STL.IsStepWindow N (zero : 𝕋) (addUp b (neg one)) :=
        ⟨w01.1, ⟨kb - 1, (Nat.sub_le _ _).trans hkb, hd⟩,
          by rw [toReal_zero, hd]; exact Nat.cast_nonneg _⟩
      refine step h ⟨⟨h2, h1, ⟨w01, h2⟩, ⟨w01, h1⟩, w, h1, h2⟩, fun ξ hs => ?_⟩
      have hs' : aux_sat p2 ξ ∧ (aux_sat p1 ξ ∨ (aux_sat (.globally zero one p2) ξ ∧
          (aux_sat (.finally zero one p1) ξ ∨
            aux_sat (.next one (.release zero (addUp b (neg one)) p1 p2)) ξ))) := hs
      simp only [aux_sat_G, aux_sat_F, aux_sat_X, aux_sat_R, Time.shift_shift, aux_nn_zero,
        aux_nn hd, Nat.cast_tsub, Nat.cast_one, zero_le, true_implies] at hs'
      rw [show ξ = Time.shift ξ 0 from (Time.shift_zero ξ).symm] at hs'
      simp only [Time.shift_shift, add_zero] at hs'
      refine (aux_sat_R ..).2 fun t _ ht => ?_
      rw [aux_nn hb] at ht
      exact aux_release_zero (p := fun t => aux_sat p1 (Time.shift ξ t))
        (q := fun t => aux_sat p2 (Time.shift ξ t)) hs'.1 hs'.2 t ht
    -- the window starts at `0` or later
    next ha0 =>
      rw [hzero] at ha0
      have hka1 : 1 ≤ ka := Nat.one_le_iff_ne_zero.2 fun hc => ha0 (by rw [ha, hc, Nat.cast_zero])
      have hkb1 : 1 ≤ kb := hka1.trans hab'
      have hda := (aux_dec hdec hka ha).2 hka1
      have hdb := (aux_dec hdec hkb hb).2 hkb1
      have w : STL.IsStepWindow N (addUp a (neg one)) (addUp b (neg one)) :=
        ⟨⟨ka - 1, (Nat.sub_le _ _).trans hka, hda⟩, ⟨kb - 1, (Nat.sub_le _ _).trans hkb, hdb⟩,
          by rw [hda, hdb]; exact_mod_cast Nat.sub_le_sub_right hab' 1⟩
      have halow : Real.toNNReal (toReal a) = (ka : ℝ≥0) := aux_nn ha
      have hbhigh : Real.toNNReal (toReal b) = (kb : ℝ≥0) := aux_nn hb
      have hka1' : (1 : ℝ≥0) ≤ ka := by exact_mod_cast hka1
      -- the later release, on the times of the trace
      have later : ∀ ξ, aux_sat (.next one (.release (addUp a (neg one)) (addUp b (neg one))
            p1 p2)) ξ → ∀ t, (ka : ℝ≥0) - 1 ≤ t → t ≤ (kb : ℝ≥0) - 1 →
            aux_sat p2 (Time.shift ξ (t + 1)) ∨ ∃ i < t, aux_sat p1 (Time.shift ξ (i + 1)) := by
        intro ξ hs
        simp only [aux_sat_X, aux_sat_R, Time.shift_shift, aux_nn hda, aux_nn hdb, Nat.cast_tsub,
          Nat.cast_one] at hs
        exact hs
      -- from one step on only `p1` now, later also `p1` within the first step
      split_ifs at h with he
      · refine step h ⟨⟨h1, w, h1, h2⟩, fun ξ hs => (aux_sat_R ..).2 ?_⟩
        rw [halow, hbhigh]
        refine aux_release_late (p := fun t => aux_sat p1 (Time.shift ξ t))
          (q := fun t => aux_sat p2 (Time.shift ξ t)) hka1' ?_
        rcases hs with h' | h'
        · exact Or.inl (by rwa [Time.shift_zero])
        · exact Or.inr (Or.inr (later ξ h'))
      · rw [ExactLe.le_iff, ha, toReal_one] at he
        have hk1 : (1 : ℝ≥0) < ka := by exact_mod_cast not_le.1 he
        refine step h ⟨⟨⟨h1, w01, h1⟩, w, h1, h2⟩, fun ξ hs => (aux_sat_R ..).2 ?_⟩
        rw [halow, hbhigh]
        refine aux_release_late (p := fun t => aux_sat p1 (Time.shift ξ t))
          (q := fun t => aux_sat p2 (Time.shift ξ t)) hka1' ?_
        rcases hs with (h' | h') | h'
        · exact Or.inl (by rwa [Time.shift_zero])
        · exact Or.inr (Or.inl ⟨hk1, (aux_sat_F ..).1 h'⟩)
        · exact Or.inr (Or.inr (later ξ h'))
  -- finally: by the operand
  | «finally» a b l =>
    rw [STL.Tree.step_sampledRewriteFloat.eq_def] at h
    simp only [if_neg htemp] at h
    obtain ⟨w, hl⟩ := hφ
    try dsimp only at h
    -- the windows of one step, and the finally of an implied operand
    have mono : ∀ {l' : STL.Tree 𝕋 𝕋 n}, aux_Good N l' l →
        aux_Good N (.finally a b l') (.finally a b l) := by
      intro l' H
      refine ⟨⟨w, H.rewritable⟩, fun ξ hs => ?_⟩
      obtain ⟨t, h1, h2, h3⟩ := (aux_sat_F' ..).1 hs
      exact (aux_sat_F' ..).2 ⟨t, h1, h2, H.imp _ h3⟩
    have inner : ∀ {m : STL.Tree 𝕋 𝕋 n}, aux_Good N m l →
        (STL.Tree.step_sampledRewriteFloat fuel m).bind
          (fun l' => STL.Tree.step_sampledRewriteFloat fuel (.finally a b l')) = some ψ →
        aux_Good N ψ (.finally a b l) := by
      intro m Hm hm
      obtain ⟨l', h1, h2⟩ := Option.bind_eq_some_iff.1 hm
      have H := step h1 Hm
      exact step h2 (mono H)
    -- a window other than one step is an until
    have asUntil : STL.Tree.step_sampledRewriteFloat fuel (.until a b .tt l) = some ψ →
        aux_Good N ψ (.finally a b l) :=
      fun h => step h ⟨⟨w, trivial, hl⟩, fun _ hs => hs⟩
    -- the operand: next, `&`, `|`, until, release, finally, globally, the rest
    cases l with
    | next c l' =>
      refine step h ⟨⟨w, hl⟩, fun ξ hs => ?_⟩
      obtain ⟨t, h1, h2, h3⟩ := (aux_sat_F' ..).1
        (show aux_sat (.finally a b l') (Time.shift ξ
          (Real.toNNReal (SoundFloatArithmetic.toReal c)))
          from hs)
      refine (aux_sat_F' ..).2 ⟨t, h1, h2, ?_⟩
      change aux_sat l' (Time.shift (Time.shift ξ t)
        (Real.toNNReal (SoundFloatArithmetic.toReal c)))
      rw [Time.shift_shift] at h3 ⊢
      rwa [add_comm]
    -- `&` under one step: one side everywhere, the other somewhere or everywhere
    | and l₁ l₂ =>
      try dsimp only at h
      split_ifs at h with h1 h2 h3
      · rw [Bool.and_eq_true, hstep] at h1
        obtain ⟨-, ha, hb⟩ := h1
        refine step h ⟨⟨⟨⟨w01, hl.1⟩, ⟨w01, hl.2⟩⟩, ⟨⟨w01, hl.1⟩, ⟨w01, hl.2⟩⟩⟩, fun ξ hs => ?_⟩
        have hs' : (aux_sat (.globally zero one l₁) ξ ∧ aux_sat (.finally zero one l₂) ξ) ∨
            (aux_sat (.finally zero one l₁) ξ ∧ aux_sat (.globally zero one l₂) ξ) := hs
        rw [aux_sat_G, aux_sat_F, aux_sat_F, aux_sat_G] at hs'
        refine (aux_sat_F' ..).2 ?_
        rw [ha, hb, Real.toNNReal_zero, Real.toNNReal_one]
        rcases hs' with ⟨hg, t, ht, hf⟩ | ⟨⟨t, ht, hf⟩, hg⟩
        · exact ⟨t, zero_le, ht, hg t ht, hf⟩
        · exact ⟨t, zero_le, ht, hf, hg t ht⟩
      · exact asUntil h
      · exact inner (self hl) h
      · exact Option.some.inj h ▸ self ⟨w, hl⟩
    -- `|` under one step: split
    | or l₁ l₂ =>
      try dsimp only at h
      split_ifs at h with h1 h2 h3
      · rw [Bool.and_eq_true, hstep] at h1
        obtain ⟨-, ha, hb⟩ := h1
        refine step h ⟨⟨⟨w01, hl.1⟩, ⟨w01, hl.2⟩⟩, fun ξ hs => ?_⟩
        have hs' : aux_sat (.finally zero one l₁) ξ ∨ aux_sat (.finally zero one l₂) ξ := hs
        rw [aux_sat_F, aux_sat_F] at hs'
        -- either operand in the first step is one of the disjunction
        refine (aux_sat_F' ..).2 ?_
        rw [ha, hb, Real.toNNReal_zero, Real.toNNReal_one]
        rcases hs' with ⟨t, ht, hf⟩ | ⟨t, ht, hf⟩
        · exact ⟨t, zero_le, ht, Or.inl hf⟩
        · exact ⟨t, zero_le, ht, Or.inr hf⟩
      · exact asUntil h
      · exact inner (self hl) h
      · exact Option.some.inj h ▸ self ⟨w, hl⟩
    -- an until under one step, unrolled once
    | «until» c d p1 p2 =>
      try dsimp only at h
      split at h
      next hbin =>
        rw [Bool.and_eq_true, hstep, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
          ExactLe.le_iff, SoundFloatArithmetic.toReal_zero] at hbin
        obtain ⟨hd0, ha, hb⟩ := hbin
        obtain ⟨⟨⟨k, hk, hc⟩, ⟨m, hm, hd⟩, hcd⟩, h1, h2⟩ := hl
        have hcd' : k ≤ m := by rw [hc, hd] at hcd; exact_mod_cast hcd
        have hm1 : 1 ≤ m :=
          Nat.one_le_iff_ne_zero.2 fun h0 => hd0 (by rw [hd, h0, Nat.cast_zero])
        -- the inner window one step shorter
        obtain ⟨w', hdc, hdd⟩ := aux_dec_window hdec hk hm hc hd hcd' hm1
        have hb1 : (1 : ℝ≥0) ≤ m := by exact_mod_cast hm1
        have hlow : (k : ℝ≥0) - 1 ≤ ((k - 1 : ℕ) : ℝ≥0) := by
          rw [Nat.cast_tsub, Nat.cast_one]
        by_cases hc0 : (ExactLe.le c zero && ExactLe.le zero c) = true
        · rw [if_pos hc0] at h
          rw [hzero] at hc0
          have hk0 : k = 0 := by exact_mod_cast hc.symm.trans hc0
          refine step h ⟨⟨⟨w01, h2⟩, ⟨w01, h1⟩, h2, ⟨h1, w01, h1⟩, w01, w', h1, h2⟩, fun ξ hs => ?_⟩
          have hs' : aux_sat (.finally zero one p2) ξ ∨ (aux_sat (.globally zero one p1) ξ ∧
              aux_sat (.next one (.or p2 (.and (.and p1 (.globally zero one p1))
                (.finally zero one (.until (maximum (addUp c (neg one)) zero)
                  (addUp d (neg one)) p1 p2))))) ξ) := hs
          -- the three ways, each with an offset in the step
          rw [aux_sat_F, aux_sat_G, aux_sat_X] at hs'
          refine (aux_sat_F' ..).2 ?_
          rw [ha, hb, Real.toNNReal_zero, Real.toNNReal_one]
          simp only [aux_sat_U, Time.shift_shift, aux_nn hc, aux_nn hd, hk0, Nat.cast_zero,
            zero_le, true_and]
          -- `p2` in the step, `p2` at the next step, or the until one step later
          rcases hs' with ⟨s, hs1, hq⟩ | ⟨hg, hq | ⟨⟨-, hg'⟩, hf⟩⟩
          · refine ⟨s, hs1, 0, zero_le, ?_, fun t' ht' => absurd ht' not_lt_zero⟩
            rwa [zero_add]
          · refine ⟨1, le_rfl, 0, zero_le, ?_, fun t' ht' => absurd ht' not_lt_zero⟩
            rwa [zero_add]
          · replace hg' := (aux_sat_G ..).1 hg'
            replace hf := (aux_sat_F ..).1 hf
            obtain ⟨σ, hσ, hu⟩ := hf
            simp only [aux_sat_U, Time.shift_shift, aux_nn hdc, aux_nn hdd, Nat.cast_tsub,
              Nat.cast_one] at hg' hu
            -- with `p1` up to the found offset, the until holds from there
            obtain ⟨t, -, ht⟩ := aux_until_shift (p := fun t => aux_sat p1 (Time.shift ξ t))
              (q := fun t => aux_sat p2 (Time.shift ξ t)) (a := 0) (a' := _) (b := (m : ℝ≥0))
              hσ (by rw [zero_tsub]; exact zero_le) hb1 hg hg' hu
            exact ⟨σ, hσ, t, ht⟩
        · rw [if_neg hc0] at h
          refine step h ⟨⟨⟨w01, h1⟩, ⟨h1, w01, h1⟩, w01, w', h1, h2⟩, fun ξ hs => ?_⟩
          have hs' : aux_sat (.globally zero one p1) ξ ∧
              aux_sat (.next one (.and (.and p1 (.globally zero one p1))
                (.finally zero one (.until (maximum (addUp c (neg one)) zero)
                  (addUp d (neg one)) p1 p2)))) ξ := hs
          rw [aux_sat_G, aux_sat_X] at hs'
          obtain ⟨hg, ⟨-, hg'⟩, hf⟩ := hs'
          -- the until one step later, started at the offset where it was found
          replace hg' := (aux_sat_G ..).1 hg'
          replace hf := (aux_sat_F ..).1 hf
          obtain ⟨σ, hσ, hu⟩ := hf
          refine (aux_sat_F' ..).2 ?_
          rw [ha, hb, Real.toNNReal_zero, Real.toNNReal_one]
          simp only [aux_sat_U, Time.shift_shift, aux_nn hc, aux_nn hd, aux_nn hdc,
            aux_nn hdd] at hg' hu ⊢
          exact ⟨σ, zero_le, hσ, aux_until_shift (p := fun t => aux_sat p1 (Time.shift ξ t))
            (q := fun t => aux_sat p2 (Time.shift ξ t)) hσ hlow (by simpa using hb1) hg hg'
            (by simpa using hu)⟩
      next =>
        split_ifs at h with h2 h3
        · exact asUntil h
        · exact inner (self hl) h
        · exact Option.some.inj h ▸ self ⟨w, hl⟩
    -- a release under one step, unrolled once
    | release c d p1 p2 =>
      try dsimp only at h
      split at h
      next hbin =>
        rw [Bool.and_eq_true, hstep, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
          ExactLe.le_iff, SoundFloatArithmetic.toReal_zero] at hbin
        obtain ⟨hd0, ha, hb⟩ := hbin
        obtain ⟨⟨⟨k, hk, hc⟩, ⟨m, hm, hd⟩, hcd⟩, h1, h2⟩ := hl
        have hcd' : k ≤ m := by rw [hc, hd] at hcd; exact_mod_cast hcd
        have hm1 : 1 ≤ m :=
          Nat.one_le_iff_ne_zero.2 fun h0 => hd0 (by rw [hd, h0, Nat.cast_zero])
        obtain ⟨w', hdc, hdd⟩ := aux_dec_window hdec hk hm hc hd hcd' hm1
        have hb1 : (1 : ℝ≥0) ≤ m := by exact_mod_cast hm1
        have hlow : (k : ℝ≥0) - 1 ≤ ((k - 1 : ℕ) : ℝ≥0) := by
          rw [Nat.cast_tsub, Nat.cast_one]
        by_cases hc0 : (ExactLe.le c zero && ExactLe.le zero c) = true
        -- the inner window starts at `0`: all three disjuncts of the rule
        · rw [if_pos hc0] at h
          rw [hzero] at hc0
          have hk0 : k = 0 := by exact_mod_cast hc.symm.trans hc0
          refine step h ⟨⟨⟨w01, h1, h2⟩, ⟨w01, h2⟩, h2, h1, ⟨w01, h2⟩, w01, w', h1, h2⟩,
            fun ξ hs => ?_⟩
          have hs' : aux_sat (.finally zero one (.and p1 p2)) ξ ∨
              (aux_sat (.globally zero one p2) ξ ∧ aux_sat (.next one (.and p2 (.or p1
                (.and (.globally zero one p2) (.finally zero one
                  (.release (maximum (addUp c (neg one)) zero) (addUp d (neg one)) p1 p2))))))
                ξ) := hs
          rw [aux_sat_F, aux_sat_G, aux_sat_X] at hs'
          refine (aux_sat_F' ..).2 ?_
          rw [ha, hb, Real.toNNReal_zero, Real.toNNReal_one]
          simp only [aux_sat_R, Time.shift_shift, aux_nn hc, aux_nn hd, hk0, Nat.cast_zero,
            zero_le, true_and, true_implies]
          -- both in the step, both at the next step, or the release one step later
          rcases hs' with ⟨s, hs1, hp, hq⟩ | ⟨hg, hq1, hp | ⟨hg', hf⟩⟩
          -- both now: the release holds at that offset
          · refine ⟨s, hs1, fun t _ => ?_⟩
            rcases eq_or_ne t 0 with rfl | ht0
            · exact Or.inl (by rwa [zero_add])
            · exact Or.inr ⟨0, pos_iff_ne_zero.2 ht0, by rwa [zero_add]⟩
          · refine ⟨0, zero_le, fun t _ => ?_⟩
            rcases le_or_gt t 1 with h1t | h1t
            · exact Or.inl (by rw [add_zero]; exact hg t h1t)
            · exact Or.inr ⟨1, h1t, by rwa [add_zero]⟩
          -- later: the release found at `σ`
          · replace hg' := (aux_sat_G ..).1 hg'
            replace hf := (aux_sat_F ..).1 hf
            obtain ⟨σ, hσ, hu⟩ := hf
            simp only [aux_sat_R, Time.shift_shift, aux_nn hdc, aux_nn hdd, hk0, Nat.zero_sub,
              Nat.cast_zero, zero_le, true_implies] at hg' hu
            refine ⟨σ, hσ, fun t ht => ?_⟩
            -- `q` from the first step, the second, or the later release
            rcases le_or_gt (t + σ) 1 with h3 | h3
            · exact Or.inl (hg _ h3)
            rcases le_or_gt (t + σ) (1 + 1) with h4 | h4
            · have := hg' (t + σ - 1) (by rwa [tsub_le_iff_right])
              rw [tsub_add_cancel_of_le h3.le] at this
              exact Or.inl this
            have ht1 : (1 : ℝ≥0) ≤ t := by
              by_contra hlt
              exact absurd h4 (not_lt.2 (add_le_add (not_le.1 hlt).le hσ))
            have he : t - 1 + (σ + 1) = t + σ := by
              rw [add_comm σ, ← add_assoc, tsub_add_cancel_of_le ht1]
            rcases hu (t - 1) (by rw [Nat.cast_tsub, Nat.cast_one]; exact tsub_le_tsub_right ht 1)
              with h' | ⟨i, hi, hp⟩
            · exact Or.inl (he ▸ h')
            -- one more step before the witness
            · refine Or.inr ⟨i + 1, (lt_tsub_iff_right.1 hi), ?_⟩
              rwa [show i + 1 + σ = i + (σ + 1) by ring]
        · rw [if_neg hc0] at h
          rw [hzero] at hc0
          have hk1 : 1 ≤ k :=
            Nat.one_le_iff_ne_zero.2 fun h0 => hc0 (by rw [hc, h0, Nat.cast_zero])
          have hk1' : (1 : ℝ≥0) ≤ k := by exact_mod_cast hk1
          -- an offset of the step from which the release holds, by each disjunct of the rule
          have done : ∀ ξ : ℝ≥0 → Fin n → ℝ, ∀ σ ≤ (1 : ℝ≥0),
              (∀ t, (k : ℝ≥0) ≤ t → t ≤ (m : ℝ≥0) → aux_sat p2 (Time.shift ξ (t + σ)) ∨
                ∃ i < t, aux_sat p1 (Time.shift ξ (i + σ))) →
              aux_sat (.finally a b (.release c d p1 p2)) ξ := by
            intro ξ σ hσ hR
            refine (aux_sat_F' ..).2 ?_
            rw [ha, hb, Real.toNNReal_zero, Real.toNNReal_one]
            refine ⟨σ, zero_le, hσ, (aux_sat_R ..).2 ?_⟩
            rw [aux_nn hc, aux_nn hd]
            simpa only [Time.shift_shift] using hR
          have now : ∀ ξ : ℝ≥0 → Fin n → ℝ, ∀ σ ≤ (1 : ℝ≥0), aux_sat p1 (Time.shift ξ σ) →
              aux_sat (.finally a b (.release c d p1 p2)) ξ := fun ξ σ hσ hp =>
            done ξ σ hσ fun t ht _ => Or.inr ⟨0, zero_lt_one.trans_le (hk1'.trans ht),
              by rwa [zero_add]⟩
          -- the same from the release one step later
          have later : ∀ ξ : ℝ≥0 → Fin n → ℝ, aux_sat (.finally zero one (aux_later c d p1 p2))
                (Time.shift ξ 1) → aux_sat (.finally a b (.release c d p1 p2)) ξ := by
            intro ξ hf
            obtain ⟨σ, hσ, hu⟩ := (aux_sat_F ..).1 hf
            simp only [aux_later, aux_sat_R, Time.shift_shift, aux_nn hdc, aux_nn hdd,
              Nat.cast_tsub, Nat.cast_one] at hu
            refine done ξ σ hσ fun t h1t h2t => ?_
            have ht1 : (1 : ℝ≥0) ≤ t := hk1'.trans h1t
            have he : ∀ x : ℝ≥0, 1 ≤ x → x - 1 + (σ + 1) = x + σ := fun x hx => by
              rw [add_comm σ, ← add_assoc, tsub_add_cancel_of_le hx]
            rcases hu (t - 1) (tsub_le_tsub_right h1t 1) (tsub_le_tsub_right h2t 1)
              with h' | ⟨i, hi, hp⟩
            · exact Or.inl (he t ht1 ▸ h')
            · exact Or.inr ⟨i + 1, lt_tsub_iff_right.1 hi,
                by rwa [show i + 1 + σ = i + (σ + 1) by ring]⟩
          -- the emitted disjuncts: `p1` in the first step, in the second, the later release
          split_ifs at h with he
          · refine step h ⟨⟨⟨w01, h1⟩, h1, w01, w', h1, h2⟩, fun ξ hs => ?_⟩
            rcases hs with h' | h'
            · obtain ⟨s, hs1, hp⟩ := (aux_sat_F ..).1 h'
              exact now ξ s hs1 hp
            rcases (aux_sat_X ..).1 h' with hp | hf
            · exact now ξ 1 le_rfl hp
            · exact later ξ hf
          · rw [ExactLe.le_iff, hc, toReal_one] at he
            have hk2 : (1 : ℝ≥0) < k := by exact_mod_cast not_le.1 he
            refine step h ⟨⟨⟨w01, h1⟩, ⟨h1, w01, h1⟩, w01, w', h1, h2⟩, fun ξ hs => ?_⟩
            rcases hs with h' | h'
            · obtain ⟨s, hs1, hp⟩ := (aux_sat_F ..).1 h'
              exact now ξ s hs1 hp
            rcases (aux_sat_X ..).1 h' with (hp | hf) | hf
            · exact now ξ 1 le_rfl hp
            -- `p1` within the second step, before every time of the window
            · obtain ⟨u, hu1, hp⟩ := (aux_sat_F ..).1 hf
              refine done ξ 1 le_rfl fun t ht _ => Or.inr ⟨u, hu1.trans_lt (hk2.trans_le ht), ?_⟩
              rwa [Time.shift_shift] at hp
            · exact later ξ hf
      next =>
        split_ifs at h with h2 h3
        · exact asUntil h
        · exact inner (self hl) h
        · exact Option.some.inj h ▸ self ⟨w, hl⟩
    -- finally inside: of one step it becomes an until
    | «finally» c d l' =>
      simp only [Bool.false_eq_true, if_false] at h
      split at h
      · exact asUntil h
      split at h
      · exact step h ⟨⟨w, hl.1, trivial, hl.2⟩, fun _ hs => hs⟩
      · exact inner (self hl) h
    -- globally inside: of one step it becomes a release
    | globally c d l' =>
      simp only [Bool.false_eq_true, if_false] at h
      split at h
      · exact asUntil h
      split at h
      · refine step h ⟨⟨w, hl.1, trivial, hl.2⟩, fun ξ hs => ?_⟩
        obtain ⟨t, h4, h5, h6⟩ := (aux_sat_F' ..).1 hs
        exact (aux_sat_F' ..).2 ⟨t, h4, h5, (aux_sat_R_ff ..).1 h6⟩
      · exact inner (self hl) h
    -- the other operands
    | _ =>
      simp only [Bool.false_eq_true, if_false] at h
      split_ifs at h with h1 h2
      · exact asUntil h
      · exact inner (self hl) h
      · exact Option.some.inj h ▸ self ⟨w, hl⟩
  -- globally: by the operand
  | globally a b l =>
    rw [STL.Tree.step_sampledRewriteFloat.eq_def] at h
    simp only [if_neg htemp] at h
    obtain ⟨w, hl⟩ := hφ
    -- the windows of one step, and the globally of an implied operand
    have mono : ∀ {l' : STL.Tree 𝕋 𝕋 n}, aux_Good N l' l →
        aux_Good N (.globally a b l') (.globally a b l) := by
      intro l' H
      refine ⟨⟨w, H.rewritable⟩, fun ξ hs => (aux_sat_G' ..).2 fun t h1 h2 => ?_⟩
      exact H.imp _ ((aux_sat_G' ..).1 hs t h1 h2)
    have inner : ∀ {m : STL.Tree 𝕋 𝕋 n}, aux_Good N m l →
        (STL.Tree.step_sampledRewriteFloat fuel m).bind
          (fun l' => STL.Tree.step_sampledRewriteFloat fuel (.globally a b l')) = some ψ →
        aux_Good N ψ (.globally a b l) := by
      intro m Hm hm
      obtain ⟨l', h1, h2⟩ := Option.bind_eq_some_iff.1 hm
      have H := step h1 Hm
      exact step h2 (mono H)
    -- a window other than one step is a release
    have asRelease : STL.Tree.step_sampledRewriteFloat fuel (.release a b .ff l) = some ψ →
        aux_Good N ψ (.globally a b l) :=
      fun h => step h ⟨⟨w, trivial, hl⟩, fun _ hs => (aux_sat_R_ff ..).1 hs⟩
    -- the operand: next, `&`, `|`, until, release, finally, globally, the rest
    cases l with
    | next c l' =>
      refine step h ⟨⟨w, hl⟩, fun ξ hs => (aux_sat_G' ..).2 fun t h1 h2 => ?_⟩
      have h3 := (aux_sat_G' ..).1
        (show aux_sat (.globally a b l') (Time.shift ξ
          (Real.toNNReal (SoundFloatArithmetic.toReal c)))
          from hs) t h1 h2
      change aux_sat l' (Time.shift (Time.shift ξ t)
        (Real.toNNReal (SoundFloatArithmetic.toReal c)))
      rw [Time.shift_shift] at h3 ⊢
      rwa [add_comm]
    -- `&` under one step: one side everywhere, the other somewhere or everywhere
    | and l₁ l₂ =>
      simp only at h
      split at h
      next h1 =>
        rw [Bool.and_eq_true, hstep] at h1
        obtain ⟨-, ha, hb⟩ := h1
        refine step h ⟨⟨⟨w01, hl.1⟩, ⟨w01, hl.2⟩⟩, fun ξ hs => (aux_sat_G' ..).2 ?_⟩
        have hs' : aux_sat (.globally zero one l₁) ξ ∧ aux_sat (.globally zero one l₂) ξ := hs
        rw [aux_sat_G, aux_sat_G] at hs'
        rw [ha, hb, Real.toNNReal_zero, Real.toNNReal_one]
        exact fun t _ ht => ⟨hs'.1 t ht, hs'.2 t ht⟩
      next =>
        split at h
        · exact asRelease h
        split at h
        · exact inner (self hl) h
        · exact Option.some.inj h ▸ self ⟨w, hl⟩
    -- `|` under one step: split
    | or l₁ l₂ =>
      simp only at h
      split at h
      next h1 =>
        rw [Bool.and_eq_true, hstep] at h1
        obtain ⟨-, ha, hb⟩ := h1
        refine step h ⟨⟨⟨w01, hl.1⟩, ⟨w01, hl.2⟩⟩, fun ξ hs => (aux_sat_G' ..).2 ?_⟩
        have hs' : aux_sat (.globally zero one l₁) ξ ∨ aux_sat (.globally zero one l₂) ξ := hs
        rw [aux_sat_G, aux_sat_G] at hs'
        rw [ha, hb, Real.toNNReal_zero, Real.toNNReal_one]
        exact fun t _ ht => hs'.imp (fun h => h t ht) (fun h => h t ht)
      next =>
        split at h
        · exact asRelease h
        split at h
        · exact inner (self hl) h
        · exact Option.some.inj h ▸ self ⟨w, hl⟩
    -- an until under one step, unrolled once
    | «until» c d p1 p2 =>
      simp only at h
      split at h
      next hbin =>
        rw [Bool.and_eq_true, hstep, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
          ExactLe.le_iff, toReal_zero] at hbin
        obtain ⟨hd0, ha, hb⟩ := hbin
        obtain ⟨⟨⟨k, hk, hc⟩, ⟨m, hm, hd⟩, hcd⟩, h1, h2⟩ := hl
        have hcd' : k ≤ m := by rw [hc, hd] at hcd; exact_mod_cast hcd
        have hm1 : 1 ≤ m :=
          Nat.one_le_iff_ne_zero.2 fun h0 => hd0 (by rw [hd, h0, Nat.cast_zero])
        -- the inner window one step shorter
        obtain ⟨w', hdc, hdd⟩ := aux_dec_window hdec hk hm hc hd hcd' hm1
        have hb1 : (1 : ℝ≥0) ≤ m := by exact_mod_cast hm1
        have hlow : (k : ℝ≥0) - 1 ≤ ((k - 1 : ℕ) : ℝ≥0) := by
          rw [Nat.cast_tsub, Nat.cast_one]
        -- the window of the inner operator starts at `0` or later
        split at h
        next hc0 =>
          rw [hzero] at hc0
          have hk0 : k = 0 := by exact_mod_cast hc.symm.trans hc0
          refine step h ⟨⟨⟨w01, h2⟩, ⟨w01, h1⟩, h2, ⟨h1, w01, h1⟩, w01, w', h1, h2⟩,
            fun ξ hs => (aux_sat_G' ..).2 ?_⟩
          have hs' : aux_sat (.globally zero one p2) ξ ∨ (aux_sat (.globally zero one p1) ξ ∧
              aux_sat (.next one (.or p2 (.and (.and p1 (.globally zero one p1))
                (.globally zero one (.until (maximum (addUp c (neg one)) zero)
                  (addUp d (neg one)) p1 p2))))) ξ) := hs
          rw [aux_sat_G, aux_sat_G, aux_sat_X] at hs'
          rw [ha, hb, Real.toNNReal_zero, Real.toNNReal_one]
          -- at every offset `s` of the step
          intro s _ hs1
          simp only [aux_sat_U, Time.shift_shift, aux_nn hc, aux_nn hd, hk0, Nat.cast_zero,
            zero_le, true_and]
          -- `p2` everywhere, `p2` at the next step, or the until one step later
          rcases hs' with hq | ⟨hg, hq | ⟨⟨-, hg'⟩, hf⟩⟩
          · refine ⟨0, zero_le, ?_, fun t' ht' => absurd ht' not_lt_zero⟩
            rw [zero_add]
            exact hq s hs1
          · refine ⟨1 - s, tsub_le_self.trans hb1, ?_, fun t' ht' => hg _ ?_⟩
            · rwa [tsub_add_cancel_of_le hs1]
            · exact (lt_tsub_iff_right.1 ht').le
          · replace hg' := (aux_sat_G ..).1 hg'
            have hu := (aux_sat_G ..).1 hf s hs1
            simp only [aux_sat_U, Time.shift_shift, aux_nn hdc, aux_nn hdd, hk0, Nat.zero_sub,
              Nat.cast_zero, Nat.cast_tsub, Nat.cast_one] at hg' hu
            obtain ⟨t, -, ht⟩ := aux_until_shift (p := fun t => aux_sat p1 (Time.shift ξ t))
              (q := fun t => aux_sat p2 (Time.shift ξ t)) (a := 0) (a' := 0) (b := (m : ℝ≥0))
              hs1 (by rw [zero_tsub]) hb1 hg hg' hu
            exact ⟨t, ht⟩
        next =>
          refine step h ⟨⟨⟨w01, h1⟩, ⟨h1, w01, h1⟩, w01, w', h1, h2⟩,
            fun ξ hs => (aux_sat_G' ..).2 ?_⟩
          -- the rule without the disjuncts for the start of the window
          have hs' : aux_sat (.globally zero one p1) ξ ∧
              aux_sat (.next one (.and (.and p1 (.globally zero one p1))
                (.globally zero one (.until (maximum (addUp c (neg one)) zero)
                  (addUp d (neg one)) p1 p2)))) ξ := hs
          rw [aux_sat_G, aux_sat_X] at hs'
          obtain ⟨hg, ⟨-, hg'⟩, hf⟩ := hs'
          replace hg' := (aux_sat_G ..).1 hg'
          -- each offset `s` takes the until started there
          rw [ha, hb, Real.toNNReal_zero, Real.toNNReal_one]
          intro s _ hs1
          have hu := (aux_sat_G ..).1 hf s hs1
          simp only [aux_sat_U, Time.shift_shift, aux_nn hc, aux_nn hd, aux_nn hdc,
            aux_nn hdd] at hg' hu ⊢
          exact aux_until_shift (p := fun t => aux_sat p1 (Time.shift ξ t))
            (q := fun t => aux_sat p2 (Time.shift ξ t)) hs1 hlow (by simpa using hb1) hg hg'
            (by simpa using hu)
      next =>
        split at h
        · exact asRelease h
        split at h
        · exact inner (self hl) h
        · exact Option.some.inj h ▸ self ⟨w, hl⟩
    -- a release under one step, unrolled once
    | release c d p1 p2 =>
      simp only at h
      split at h
      next hbin =>
        rw [Bool.and_eq_true, hstep, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
          ExactLe.le_iff, toReal_zero] at hbin
        obtain ⟨hd0, ha, hb⟩ := hbin
        obtain ⟨⟨⟨k, hk, hc⟩, ⟨m, hm, hd⟩, hcd⟩, h1, h2⟩ := hl
        have hcd' : k ≤ m := by rw [hc, hd] at hcd; exact_mod_cast hcd
        have hm1 : 1 ≤ m :=
          Nat.one_le_iff_ne_zero.2 fun h0 => hd0 (by rw [hd, h0, Nat.cast_zero])
        obtain ⟨w', hdc, hdd⟩ := aux_dec_window hdec hk hm hc hd hcd' hm1
        have hb1 : (1 : ℝ≥0) ≤ m := by exact_mod_cast hm1
        -- the window of the inner operator starts at `0` or later
        split at h
        next hc0 =>
          rw [hzero] at hc0
          have hk0 : k = 0 := by exact_mod_cast hc.symm.trans hc0
          refine step h ⟨⟨⟨w01, h2⟩, ⟨w01, h1⟩, h2, h1, ⟨w01, h2⟩, w01, w', h1, h2⟩,
            fun ξ hs => (aux_sat_G' ..).2 ?_⟩
          have hs' : aux_sat (.globally zero one p2) ξ ∧ (aux_sat (.globally zero one p1) ξ ∨
              aux_sat (.next one (.and p2 (.or p1 (.and (.globally zero one p2)
                (.globally zero one (.release (maximum (addUp c (neg one)) zero)
                  (addUp d (neg one)) p1 p2)))))) ξ) := hs
          -- at every offset `s` and time `t`
          rw [aux_sat_G, aux_sat_G, aux_sat_X] at hs'
          obtain ⟨hq, hs'⟩ := hs'
          -- every offset of the step starts its own until
          rw [ha, hb, Real.toNNReal_zero, Real.toNNReal_one]
          intro s _ hs1
          simp only [aux_sat_R, Time.shift_shift, aux_nn hc, aux_nn hd, hk0, Nat.cast_zero,
            zero_le, true_implies]
          intro t ht
          -- `p1` over the step, at the next step, or the release one step later
          rcases hs' with hg | ⟨hq1, hp | ⟨-, hf⟩⟩
          · rcases eq_or_ne t 0 with rfl | ht0
            · exact Or.inl (by rw [zero_add]; exact hq s hs1)
            · exact Or.inr ⟨0, pos_iff_ne_zero.2 ht0, by rw [zero_add]; exact hg s hs1⟩
          · rcases le_or_gt (t + s) 1 with h3 | h3
            · exact Or.inl (hq _ h3)
            refine Or.inr ⟨1 - s, ?_, by rwa [tsub_add_cancel_of_le hs1]⟩
            rwa [tsub_lt_iff_right hs1]
          · have hR : ∀ σ ≤ 1, ∀ u ≤ (m : ℝ≥0) - 1,
                aux_sat p2 (Time.shift ξ (u + (σ + 1))) ∨
                  ∃ i < u, aux_sat p1 (Time.shift ξ (i + (σ + 1))) := by
              intro σ hσ u hu
              -- the later release, read at an offset of the step
              have := (aux_sat_G ..).1 hf σ hσ
              simp only [aux_sat_R, Time.shift_shift, aux_nn hdc, aux_nn hdd, hk0, Nat.zero_sub,
                Nat.cast_zero, zero_le, true_implies, Nat.cast_tsub, Nat.cast_one] at this
              exact this u hu
            have := aux_release_window (p := fun t => aux_sat p1 (Time.shift ξ t))
              (q := fun t => aux_sat p2 (Time.shift ξ t)) hb1 hq hR s hs1 t ht
            simpa only [add_comm] using this
        next hc0 =>
          rw [hzero] at hc0
          have hk1 : 1 ≤ k :=
            Nat.one_le_iff_ne_zero.2 fun h0 => hc0 (by rw [hc, h0, Nat.cast_zero])
          have hk1' : (1 : ℝ≥0) ≤ k := by exact_mod_cast hk1
          -- the release at every offset of the step
          have done : ∀ ξ : ℝ≥0 → Fin n → ℝ, (∀ s ≤ (1 : ℝ≥0), ∀ t, (k : ℝ≥0) ≤ t →
                t ≤ (m : ℝ≥0) → aux_sat p2 (Time.shift ξ (t + s)) ∨
                ∃ i < t, aux_sat p1 (Time.shift ξ (i + s))) →
              aux_sat (.globally a b (.release c d p1 p2)) ξ := by
            intro ξ hR
            refine (aux_sat_G' ..).2 ?_
            rw [ha, hb, Real.toNNReal_zero, Real.toNNReal_one]
            intro s _ hs1
            refine (aux_sat_R ..).2 ?_
            rw [aux_nn hc, aux_nn hd]
            simpa only [Time.shift_shift] using hR s hs1
          -- `p1` over the first step holds now, at every offset
          have now : ∀ ξ : ℝ≥0 → Fin n → ℝ, aux_sat (.globally zero one p1) ξ →
              aux_sat (.globally a b (.release c d p1 p2)) ξ := fun ξ hg =>
            done ξ fun s hs1 t ht _ => Or.inr ⟨0, zero_lt_one.trans_le (hk1'.trans ht),
              by rw [zero_add]; exact (aux_sat_G ..).1 hg s hs1⟩
          -- the same from the release one step later
          have later : ∀ ξ : ℝ≥0 → Fin n → ℝ, aux_sat (.globally zero one (aux_later c d p1 p2))
                (Time.shift ξ 1) → aux_sat (.globally a b (.release c d p1 p2)) ξ := by
            intro ξ hf
            refine done ξ fun s hs1 t h1t h2t => ?_
            have hu := (aux_sat_G ..).1 hf s hs1
            simp only [aux_later, aux_sat_R, Time.shift_shift, aux_nn hdc, aux_nn hdd,
              Nat.cast_tsub, Nat.cast_one] at hu
            have ht1 : (1 : ℝ≥0) ≤ t := hk1'.trans h1t
            have he : ∀ x : ℝ≥0, 1 ≤ x → x - 1 + (s + 1) = x + s := fun x hx => by
              rw [add_comm s, ← add_assoc, tsub_add_cancel_of_le hx]
            rcases hu (t - 1) (tsub_le_tsub_right h1t 1) (tsub_le_tsub_right h2t 1)
              with h' | ⟨i, hi, hp⟩
            · exact Or.inl (he t ht1 ▸ h')
            · exact Or.inr ⟨i + 1, lt_tsub_iff_right.1 hi,
                by rwa [show i + 1 + s = i + (s + 1) by ring]⟩
          -- the emitted disjuncts: `p1` over the first step, after it, the later release
          split_ifs at h with he
          · refine step h ⟨⟨⟨w01, h1⟩, w01, w', h1, h2⟩, fun ξ hs => ?_⟩
            rcases hs with h' | h'
            · exact now ξ h'
            · exact later ξ ((aux_sat_X ..).1 h')
          · rw [ExactLe.le_iff, hc, toReal_one] at he
            have hk2 : (1 : ℝ≥0) < k := by exact_mod_cast not_le.1 he
            refine step h ⟨⟨⟨w01, h1⟩, h1, w01, w', h1, h2⟩, fun ξ hs => ?_⟩
            rcases hs with h' | h'
            · exact now ξ h'
            rcases (aux_sat_X ..).1 h' with hp | hf
            -- `p1` after the first step, before every time of the window
            · refine done ξ fun s hs1 t ht _ => Or.inr ⟨1 - s,
                tsub_le_self.trans_lt (hk2.trans_le ht), ?_⟩
              rwa [tsub_add_cancel_of_le hs1]
            · exact later ξ hf
      next =>
        split at h
        · exact asRelease h
        split at h
        · exact inner (self hl) h
        · exact Option.some.inj h ▸ self ⟨w, hl⟩
    -- globally inside: of one step it becomes a release
    | globally c d l' =>
      simp only [Bool.false_eq_true, if_false] at h
      split at h
      · exact asRelease h
      split at h
      · refine step h ⟨⟨w, hl.1, trivial, hl.2⟩,
          fun ξ hs => (aux_sat_G' ..).2 fun t h1 h2 => ?_⟩
        exact (aux_sat_R_ff ..).1 ((aux_sat_G' ..).1 hs t h1 h2)
      · exact inner (self hl) h
    -- finally inside: of one step it becomes an until
    | «finally» c d l' =>
      simp only [Bool.false_eq_true, if_false] at h
      split at h
      · exact asRelease h
      split at h
      · exact step h ⟨⟨w, hl.1, trivial, hl.2⟩, fun _ hs => hs⟩
      · exact inner (self hl) h
    -- the other operands
    | _ =>
      simp only [Bool.false_eq_true, if_false] at h
      split at h
      · exact asRelease h
      split at h
      · exact inner (self hl) h
      · exact Option.some.inj h ▸ self ⟨w, hl⟩
  -- next: the operand, a constant without the next
  | next a l =>
    rw [STL.Tree.step_sampledRewriteFloat.eq_def] at h
    simp only [if_neg htemp] at h
    try dsimp only at h
    obtain ⟨l', hl, rfl⟩ := Option.map_eq_some_iff.1 h
    have H : aux_Good N l' l := ih l l' hl hφ
    have H' : aux_Good N (.next a l') (.next a l) := ⟨H.rewritable, fun ξ hs => H.imp _ hs⟩
    cases l' with
    | tt => exact ⟨trivial, fun ξ _ => H.imp _ trivial⟩
    | ff => exact ⟨trivial, fun ξ hs => hs.elim⟩
    | _ => exact H'
  -- `&`: a `false` absorbs, a `true` drops
  | and l r =>
    rw [STL.Tree.step_sampledRewriteFloat.eq_def] at h
    simp only [if_neg htemp] at h
    try dsimp only at h
    obtain ⟨l', hl, h⟩ := Option.bind_eq_some_iff.1 h
    have Hl : aux_Good N l' l := ih l l' hl hφ.1
    by_cases hlff : l' = .ff
    · subst hlff
      exact Option.some.inj h ▸ ⟨trivial, fun ξ hs => hs.elim⟩
    split at h
    · exact absurd rfl hlff
    obtain ⟨r', hr, rfl⟩ := Option.map_eq_some_iff.1 h
    have Hr : aux_Good N r' r := ih r r' hr hφ.2
    have both : ∀ ξ, aux_sat l' ξ → aux_sat r' ξ → aux_sat (.and l r) ξ :=
      fun ξ h1 h2 => ⟨Hl.imp ξ h1, Hr.imp ξ h2⟩
    split
    · exact ⟨trivial, fun ξ hs => hs.elim⟩
    · exact ⟨Hr.rewritable, fun ξ hs => both ξ trivial hs⟩
    · exact ⟨Hl.rewritable, fun ξ hs => both ξ hs trivial⟩
    · exact ⟨⟨Hl.rewritable, Hr.rewritable⟩, fun ξ hs => both ξ hs.1 hs.2⟩
  -- `|`: a `true` absorbs, a `false` drops
  | or l r =>
    rw [STL.Tree.step_sampledRewriteFloat.eq_def] at h
    simp only [if_neg htemp] at h
    try dsimp only at h
    obtain ⟨l', hl, h⟩ := Option.bind_eq_some_iff.1 h
    have Hl : aux_Good N l' l := ih l l' hl hφ.1
    by_cases hltt : l' = .tt
    · subst hltt
      exact Option.some.inj h ▸ ⟨trivial, fun ξ _ => Or.inl (Hl.imp ξ trivial)⟩
    split at h
    · exact absurd rfl hltt
    obtain ⟨r', hr, rfl⟩ := Option.map_eq_some_iff.1 h
    have Hr : aux_Good N r' r := ih r r' hr hφ.2
    split
    · exact ⟨trivial, fun ξ _ => Or.inr (Hr.imp ξ trivial)⟩
    · exact ⟨Hr.rewritable, fun ξ hs => Or.inr (Hr.imp ξ hs)⟩
    · exact ⟨Hl.rewritable, fun ξ hs => Or.inl (Hl.imp ξ hs)⟩
    · exact ⟨⟨Hl.rewritable, Hr.rewritable⟩, fun ξ hs => hs.imp (Hl.imp ξ) (Hr.imp ξ)⟩

/-! The well-formedness of the result. -/

/-- A formula without temporal operators is well formed. -/
private theorem aux_wf_atemporal (φ : STL.Tree ℝ≥0 ℝ n) (h : φ.temporal = false) : -- --- CONCL ---
    φ.IsWellFormed := by -- --- PROOF ---
  induction φ with
  | tt | ff | cmp => trivial
  | not φ ih => exact ih h
  | and φ ψ ih₁ ih₂ =>
    simp only [STL.Tree.temporal, Bool.or_eq_false_iff] at h
    exact ⟨ih₁ h.1, ih₂ h.2⟩
  | or φ ψ ih₁ ih₂ =>
    simp only [STL.Tree.temporal, Bool.or_eq_false_iff] at h
    exact ⟨ih₁ h.1, ih₂ h.2⟩
  | «until» | release | «finally» | globally | next => simp [STL.Tree.temporal] at h

omit [ExactLe 𝕋] [ToRat 𝕋] in
/-- Mapping the numbers keeps the operators. -/
private theorem aux_temporal_toReal (φ : STL.Tree 𝕋 𝕋 n) : φ.toReal.temporal = φ.temporal := by
  induction φ <;> simp_all [STL.Tree.toReal, STL.Tree.map, STL.Tree.temporal]

omit [ExactLe 𝕋] [ToRat 𝕋] in
/-- A rewritable formula is well formed. -/
private theorem aux_wf_rewritable {N : ℕ} (φ : STL.Tree 𝕋 𝕋 n)
    (h : φ.IsRewritable N) : -- --- CONCL ---
    φ.toReal.IsWellFormed := by -- --- PROOF ---
  induction φ with
  | tt | ff | cmp => trivial
  | not φ _ => exact aux_wf_atemporal _ ((aux_temporal_toReal φ).trans h)
  | and φ ψ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | or φ ψ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | «until» a b φ ψ ih₁ ih₂ => exact ⟨Real.toNNReal_mono h.1.2.2, ih₁ h.2.1, ih₂ h.2.2⟩
  | release a b φ ψ ih₁ ih₂ => exact ⟨Real.toNNReal_mono h.1.2.2, ih₁ h.2.1, ih₂ h.2.2⟩
  | «finally» a b φ ih => exact ⟨Real.toNNReal_mono h.1.2.2, ih h.2⟩
  | globally a b φ ih => exact ⟨Real.toNNReal_mono h.1.2.2, ih h.2⟩
  | next a φ ih => exact ih h

/-- `eliminateTrueFalse` keeps the intervals non-empty. -/
private theorem aux_wf_eliminate (φ : STL.Tree ℝ≥0 ℝ n) (h : φ.IsWellFormed) : -- --- CONCL ---
    φ.eliminateTrueFalse.IsWellFormed := by -- --- PROOF ---
  -- each rewrite returns a constant, an operand, or a node with the same window
  unfold STL.Tree.eliminateTrueFalse
  induction φ with
  | tt | ff | cmp => trivial
  | not φ ih =>
    have ih := ih h
    simp only [STL.Tree.eliminateTrueFalseWith]
    split <;> simp_all [STL.Tree.IsWellFormed]
  | and φ ψ ih₁ ih₂ =>
    have ih₁ := ih₁ h.1
    have ih₂ := ih₂ h.2
    simp only [STL.Tree.eliminateTrueFalseWith]
    split <;> simp_all [STL.Tree.IsWellFormed]
  | or φ ψ ih₁ ih₂ =>
    have ih₁ := ih₁ h.1
    have ih₂ := ih₂ h.2
    simp only [STL.Tree.eliminateTrueFalseWith]
    split <;> simp_all [STL.Tree.IsWellFormed]
  | «until» a b φ ψ ih₁ ih₂ =>
    have ih₁ := ih₁ h.2.1
    -- the node by the constants among its operands
    have ih₂ := ih₂ h.2.2
    simp only [STL.Tree.eliminateTrueFalseWith]
    split <;> simp_all [STL.Tree.IsWellFormed]
  | release a b φ ψ ih₁ ih₂ =>
    have ih₁ := ih₁ h.2.1
    have ih₂ := ih₂ h.2.2
    simp only [STL.Tree.eliminateTrueFalseWith]
    split <;> simp_all [STL.Tree.IsWellFormed]
  | «finally» a b φ ih =>
    have ih := ih h.2
    simp only [STL.Tree.eliminateTrueFalseWith]
    split <;> simp_all [STL.Tree.IsWellFormed]
  | globally a b φ ih =>
    have ih := ih h.2
    simp only [STL.Tree.eliminateTrueFalseWith]
    split <;> simp_all [STL.Tree.IsWellFormed]
  | next a φ ih =>
    have ih := ih h
    simp only [STL.Tree.eliminateTrueFalseWith]
    split <;> simp_all [STL.Tree.IsWellFormed]


-- =======================================  MAIN THEOREM  ======================================= --

/-- A trace that satisfies the formula in sampled time satisfies the formula. -/
theorem STL.Tree.sat_of_sat_sampledTimeFloat (tol dt : 𝕋) (nnf : Bool) (fuel N : ℕ)
    (φ ψ : STL.Tree 𝕋 𝕋 n) (ξ : ℝ≥0 → Fin n → ℝ) (hdt : 0 < SoundFloatArithmetic.toReal dt)
    (hx : φ.HasExactSteps tol dt) (hb : φ.HasBoundsIn (N * SoundFloatArithmetic.toReal dt))
    (hN : 1 ≤ N)
    (htime : ∀ k : ℤ, 0 ≤ k → k ≤ N → SoundFloatArithmetic.toReal (mulUp
      (if 0 ≤ k then ratUp (k : ℚ) else neg (ratUp ((-k : ℤ) : ℚ))) (one : 𝕋)) = k)
    (hdec : ∀ (a : 𝕋) (k : ℕ), k ≤ N → SoundFloatArithmetic.toReal a = k →
      SoundFloatArithmetic.toReal (addUp a (neg one)) = (k : ℝ) - 1)
    (hrw : (STL.Tree.scaleTimeFloat tol dt one
      (if nnf then φ.negationNormalForm else φ)).IsRewritable N)
    : -- --- CONCL ---
    ∀ χ ∈ φ.sampledTimeFloat tol dt nnf fuel, χ = ψ →
      χ.toReal.Satisfies (fun s => ξ (s * Real.toNNReal (SoundFloatArithmetic.toReal dt))) →
        χ.toReal.IsWellFormed ∧ φ.toReal.Satisfies ξ := by -- --- PROOF ---
  rintro _ h rfl hs
  obtain ⟨ψ₀, h₀, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨hr, himp⟩ := aux_sat_rewrite N hN hdec fuel _ ψ₀ h₀ hrw
  have hwf : ψ₀.toReal.IsWellFormed := aux_wf_rewritable ψ₀ hr
  rw [STL.Tree.eliminateTrueFalse_toReal]
  refine ⟨aux_wf_eliminate _ hwf, ?_⟩
  rw [STL.Tree.eliminateTrueFalse_toReal, STL.Tree.sat_eliminateTrueFalse _ hwf] at hs
  exact STL.Tree.sat_of_sat_scaleTimeFloat_one tol dt nnf N φ ξ hdt hx hb htime (himp _ hs)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
