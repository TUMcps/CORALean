module

public import CORALean.Specification.FiniteSignal.Definitions.IsValid
public import CORALean.Specification.FiniteSignal.Operations.Basic
public import CORALean.Specification.FiniteSignal.Operations.ToKleeneSignal
public import CORALean.Specification.KleeneSignal.Theorems.SetSpec
public import CORALean.Specification.KleeneSignal.Theorems.SetMapTime
public import CORALean.Specification.KleeneSignal.Theorems.IndicatorSpec
public import CORALean.Specification.KleeneSignal.Theorems.IndicatorMapTime

@[expose] public section

/-!
# The signal of a finite signal has its values

## Inputs
* `s` – finite signal

## Hypotheses
* `hs` – the signal is valid

## Conclusion
* the converted signal is valid, and at every `t ≥ 0` it has the value of the cell of `t`, the
  last value after the duration
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ExactLe 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The times of a cell `[lo, hi)`. -/
private theorem STLInterval.aux_mem_cell (lo hi : 𝕋) (h : 0 ≤ toReal lo) (t : ℝ) : -- --- CONCL ---
    t ∈ (STLInterval.stlInterval lo (some hi) true false h).set ↔
      toReal lo ≤ t ∧ t < toReal hi := by -- --- PROOF ---
  have hhi : STLInterval.toEReal (some hi : WithTop 𝕋) = ((toReal hi : ℝ) : EReal) := rfl
  have hlo : STLInterval.toEReal (lo : WithTop 𝕋) = ((toReal lo : ℝ) : EReal) := rfl
  unfold STLInterval.stlInterval
  dsimp only
  split
  next hne =>
    simp only [STLInterval.set, STLInterval.rawSet, Set.mem_setOf_eq, hhi, EReal.coe_lt_coe_iff,
      EReal.coe_eq_coe_iff, Bool.false_eq_true, false_and, or_false, true_and]
    exact and_congr_left fun _ => le_iff_lt_or_eq.symm
  next hne =>
    simp only [STLInterval.set, Set.mem_empty_iff_false, false_iff, not_and, not_lt]
    refine fun h1 => le_trans (le_of_not_gt fun h2 => hne (Or.inl ?_)) h1
    rw [hlo, hhi]
    exact EReal.coe_lt_coe_iff.2 h2

/-- Setting ascending cells from `lo` on: the value of the cell of `t`, else the old one. -/
private theorem aux_setCells (cells : List (𝕋 × Kleene)) (sig : KleeneSignal 𝕋) (lo : 𝕋)
    (hsig : (sig.mapTime toReal).IsValid) (hlo : 0 ≤ toReal lo)
    (hc : (toReal lo :: cells.map (fun c => toReal c.1)).Pairwise (· ≤ ·)) : -- --- CONCL ---
    ((FiniteSignal.step_setCells sig lo cells).mapTime toReal).IsValid ∧ ∀ t : ℝ, 0 ≤ t →
      ((FiniteSignal.step_setCells sig lo cells).mapTime toReal).at t =
        if t < toReal lo then (sig.mapTime toReal).at t
        else ((cells.find? (fun c => decide (t < toReal c.1))).map Prod.snd).getD
          ((sig.mapTime toReal).at t) := by -- --- PROOF ---
  induction cells generalizing sig lo with
  | nil => exact ⟨hsig, fun t _ => by simp [FiniteSignal.step_setCells]⟩
  | cons c rest ih =>
    obtain ⟨hi, v⟩ := c
    have hle : ExactLe.le zero lo = true := by rw [ExactLe.le_iff, toReal_zero]; exact hlo
    rw [List.map_cons, List.pairwise_cons] at hc
    obtain ⟨hlo', hrest⟩ := hc
    have hlohi : toReal lo ≤ toReal hi := hlo' _ List.mem_cons_self
    -- the signal with the first cell set
    set I := STLInterval.stlInterval lo (some hi) true false
      (by rw [ExactLe.le_iff, toReal_zero] at hle; exact hle) with hI
    have hmem : ∀ t : ℝ, t ∈ I.toRealInterval.set ↔ toReal lo ≤ t ∧ t < toReal hi :=
      fun t => by
        rw [STLInterval.set_toRealInterval]
        exact STLInterval.aux_mem_cell lo hi _ t
    have hstep : FiniteSignal.step_setCells sig lo ((hi, v) :: rest)
        = FiniteSignal.step_setCells (sig.set I v) hi rest := by
      rw [FiniteSignal.step_setCells, dif_pos hle]
    have hspec := KleeneSignal.set_spec _ hsig I.toRealInterval v
    rw [← KleeneSignal.set_mapTime] at hspec
    have := ih (sig.set I v) hi hspec.1 (hlo.trans hlohi) hrest
    rw [hstep]
    refine ⟨this.1, fun t ht => ?_⟩
    rw [this.2 t ht]
    -- before the cell, in it, or after it
    by_cases h1 : t < toReal lo
    · have h2 : t < toReal hi := h1.trans_le hlohi
      rw [if_pos h2, if_pos h1]
      exact (hspec.2 t ht).2 fun h => (not_le.2 h1) ((hmem t).1 h).1
    rw [if_neg h1]
    by_cases h2 : t < toReal hi
    · rw [if_pos h2, List.find?_cons_of_pos (by simpa using h2)]
      exact (hspec.2 t ht).1 ((hmem t).2 ⟨not_lt.1 h1, h2⟩)
    · rw [if_neg h2, List.find?_cons_of_neg (by simpa using h2),
        (hspec.2 t ht).2 fun h => h2 ((hmem t).1 h).2]


-- =======================================  MAIN THEOREM  ======================================= --

/-- The converted signal has the values of the finite signal. -/
theorem FiniteSignal.toKleeneSignal_spec (s : FiniteSignal 𝕋 Kleene)
    (hs : (s.mapTime toReal).IsValid) : -- --- CONCL ---
    (s.toKleeneSignal.mapTime toReal).IsValid ∧ ∀ t : ℝ, 0 ≤ t →
      (s.toKleeneSignal.mapTime toReal).at t =
        (((s.time.zip s.value).find? (fun c => decide (t < toReal c.1))).map Prod.snd).getD
          (s.value.getLast?.getD Kleene.uu) := by -- --- PROOF ---
  obtain ⟨-, hlen, hsorted, -, hnn⟩ := hs
  have hlen' : s.time.length = s.value.length := by
    simpa [FiniteSignal.mapTime] using hlen
  set last := s.value.getLast?.getD Kleene.uu with hlast
  have h0 := KleeneSignal.indicator_spec
    (STLInterval.empty : STLInterval 𝕋).toRealInterval last last
  rw [← KleeneSignal.indicator_mapTime] at h0
  -- the ends of the cells ascend from `0`
  have hsub : ((s.time.zip s.value).map (fun c => toReal c.1)).Sublist
      (s.time.map toReal) := by
    have : (s.time.zip s.value).map (fun c => toReal c.1)
        = ((s.time.zip s.value).map Prod.fst).map toReal := by rw [List.map_map]; rfl
    rw [this]
    rw [List.map_fst_zip hlen'.le]
  have hc : (toReal (zero : 𝕋) :: (s.time.zip s.value).map (fun c => toReal c.1)).Pairwise
      (· ≤ ·) := by
    rw [List.pairwise_cons, toReal_zero]
    exact ⟨fun x hx => hnn x (hsub.subset hx), (hsorted.imp le_of_lt).sublist hsub⟩
  have h := aux_setCells (s.time.zip s.value) _ zero h0.1 (by rw [toReal_zero]) hc
  refine ⟨h.1, fun t ht => ?_⟩
  have hat : ((KleeneSignal.indicator (STLInterval.empty : STLInterval 𝕋) last last).mapTime
      toReal).at t = last := by
    by_cases hm : t ∈ (STLInterval.empty : STLInterval 𝕋).toRealInterval.set
    exacts [(h0.2 t ht).1 hm, (h0.2 t ht).2 hm]
  change ((FiniteSignal.step_setCells _ _ _).mapTime toReal).at t = _
  rw [h.2 t ht, toReal_zero, if_neg (not_lt.2 ht), hat]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
