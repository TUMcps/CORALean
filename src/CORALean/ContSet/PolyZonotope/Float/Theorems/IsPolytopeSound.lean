module

public import CORALean.ContSet.PolyZonotope.Float.Operations.IsPolytope
public import CORALean.ContSet.PolyZonotope.Float.Theorems.MemNominalSet
public import CORALean.ContSet.Zonotope.Real.Theorems.MemToSet
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-!
# A certified polynomial zonotope is a polytope

Whenever `isPolytope` answers `true`, the set is a zonotope. In one dimension it is the image of a
connected compact set, an interval. Where no factor is shared, every monomial takes all values of
`[-1, 1]`, of `[0, 1]` if its exponents are even, or only `1` without a factor, and the others do
not restrict it: a zonotope with the generators halved and the center moved for the even ones.

## Inputs
* `pZ` – polynomial zonotope

## Hypotheses
* `h` – the answer is `true`

## Conclusion
* a zonotope is the same set
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The middle and the half width of the values of a monomial, by its exponents. -/
private noncomputable def aux_range {p : ℕ} (e : Fin p → ℕ) : ℝ × ℝ :=
  open Classical in
  if ∀ k, e k = 0 then (1, 0) else if ∀ k, Even (e k) then (1 / 2, 1 / 2) else (0, 1)

/-- The value of a monomial is in its range. -/
private theorem aux_mem {p : ℕ} (e : Fin p → ℕ) {a : Fin p → ℝ}
    (ha : ∀ k, |a k| ≤ 1) : -- --- CONCL ---
    ∃ t : ℝ, |t| ≤ 1 ∧ ∏ k, a k ^ e k = (aux_range e).1 + (aux_range e).2 * t := by -- --- PROOF ---
  have h1 : |∏ k, a k ^ e k| ≤ 1 := by
    rw [Finset.abs_prod]
    refine Finset.prod_le_one (fun k _ => abs_nonneg _) fun k _ => ?_
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (ha k)
  unfold aux_range
  split_ifs with h0 he
  · exact ⟨0, by simp, by simp [h0]⟩
  -- even exponents: not negative
  · have h2 : 0 ≤ ∏ k, a k ^ e k := Finset.prod_nonneg fun k _ => (he k).pow_nonneg _
    refine ⟨2 * ∏ k, a k ^ e k - 1, ?_, by ring⟩
    have := (abs_le.mp h1).2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · exact ⟨_, h1, by simp⟩

/-- A root of a power, of the value one at one. -/
private theorem aux_root {e : ℕ} {s lo : ℝ} (hlo : lo ≤ 1) (h1 : lo ^ e ≤ s) (h2 : s ≤ 1) :
    ∃ r, lo ≤ r ∧ r ≤ 1 ∧ r ^ e = s := by
  obtain ⟨r, hr, hs⟩ := intermediate_value_Icc hlo ((continuous_pow e).continuousOn)
    (Set.mem_Icc.mpr ⟨h1, by simpa using h2⟩)
  exact ⟨r, hr.1, hr.2, hs⟩

/-- Every value of the range is one of the monomial, at factors that are one where it has none. -/
private theorem aux_reach {p : ℕ} (e : Fin p → ℕ) {t : ℝ} (ht : |t| ≤ 1) : -- --- CONCL ---
    ∃ b : Fin p → ℝ, (∀ k, |b k| ≤ 1) ∧ (∀ k, e k = 0 → b k = 1) ∧
      ∏ k, b k ^ e k = (aux_range e).1 + (aux_range e).2 * t := by -- --- PROOF ---
  have hb := abs_le.mp ht
  -- one factor `r` at `k₀`, the others one
  have key : ∀ (k₀ : Fin p) (r s : ℝ), e k₀ ≠ 0 → |r| ≤ 1 → r ^ e k₀ = s →
      ∃ b : Fin p → ℝ, (∀ k, |b k| ≤ 1) ∧ (∀ k, e k = 0 → b k = 1) ∧ ∏ k, b k ^ e k = s := by
    intro k₀ r s h0 hr hs
    refine ⟨Function.update 1 k₀ r, fun k => ?_, fun k hk => ?_, ?_⟩
    · by_cases h : k = k₀
      · simpa [h] using hr
      · simp [h]
    · have h : k ≠ k₀ := fun h => h0 (h ▸ hk)
      simp [h]
    · rw [Finset.prod_eq_single k₀ (fun k _ h => by simp [h]) (by simp)]
      simpa using hs
  unfold aux_range
  split_ifs with h0 he
  · exact ⟨1, by simp, by simp, by simp⟩
  -- even exponents: a root in `[0, 1]`
  · push Not at h0
    obtain ⟨k₀, hk⟩ := h0
    obtain ⟨r, hr0, hr1, hr⟩ := aux_root (e := e k₀) (s := 1 / 2 + 1 / 2 * t) zero_le_one
      (by rw [zero_pow hk]; linarith) (by linarith)
    exact key k₀ r _ hk (abs_le.mpr ⟨by linarith, hr1⟩) hr
  -- an odd exponent: a root in `[-1, 1]`
  · push Not at he
    obtain ⟨k₀, hk⟩ := he
    have ho : Odd (e k₀) := Nat.not_even_iff_odd.mp hk
    obtain ⟨r, hr0, hr1, hr⟩ := aux_root (e := e k₀) (s := 0 + 1 * t)
      (by norm_num : (-1 : ℝ) ≤ 1) (by rw [ho.neg_one_pow]; linarith) (by linarith)
    exact key k₀ r _ (fun h => by simp [h] at hk) (abs_le.mpr ⟨hr0, hr1⟩) hr

/-- Factors for every monomial at once, where none is shared. -/
private theorem aux_joint {p h : ℕ} {E : Fin p → Fin h → ℕ}
    (hE : ∀ k l m, l = m ∨ E k l = 0 ∨ E k m = 0) {t : Fin h → ℝ}
    (ht : ∀ l, |t l| ≤ 1) : -- --- CONCL ---
    ∃ a : Fin p → ℝ, (∀ k, |a k| ≤ 1) ∧ ∀ l, Real.PolyZonotope.monomial E a l =
      (aux_range (E · l)).1 + (aux_range (E · l)).2 * t l := by -- --- PROOF ---
  choose b hb1 hb0 hb using fun l => aux_reach (E · l) (ht l)
  refine ⟨fun k => ∏ m, b m k, fun k => ?_, fun l => ?_⟩
  · rw [Finset.abs_prod]
    exact Finset.prod_le_one (fun _ _ => abs_nonneg _) fun m _ => hb1 m k
  · rw [← hb l, Real.PolyZonotope.monomial]
    refine Finset.prod_congr rfl fun k _ => ?_
    by_cases h0 : E k l = 0
    · simp [h0]
    · rw [Finset.prod_eq_single l (fun m _ hm => ?_) (by simp)]
      exact hb0 m k (((hE k l m).resolve_left (Ne.symm hm)).resolve_left h0)

/-- The set in one dimension: an interval. -/
private theorem aux_line {S : Set (Vec ℝ 1)} (hc : IsCompact S)
    (hs : IsConnected S) : -- --- CONCL ---
    ∃ Z : Real.Zonotope (Vec ℝ 1), Z.toSet = S := by -- --- PROOF ---
  have hev : Continuous fun x : Vec ℝ 1 => x 0 := continuous_apply 0
  have hI := eq_Icc_of_connected_compact (hs.image _ hev.continuousOn) (hc.image hev)
  set lo := sInf ((fun x : Vec ℝ 1 => x 0) '' S)
  set hi := sSup ((fun x : Vec ℝ 1 => x 0) '' S)
  have hle : lo ≤ hi := by
    obtain ⟨x, hx⟩ := hs.nonempty
    have : x 0 ∈ Set.Icc lo hi := hI ▸ Set.mem_image_of_mem _ hx
    exact this.1.trans this.2
  -- a point is in the set if its coordinate is in the interval
  have hmem : ∀ x : Vec ℝ 1, x ∈ S ↔ x 0 ∈ Set.Icc lo hi := fun x => by
    rw [← hI]
    refine ⟨Set.mem_image_of_mem _, ?_⟩
    rintro ⟨y, hy, hyx⟩
    rwa [show x = y from funext fun i => by rw [Subsingleton.elim i 0]; exact hyx.symm]
  refine ⟨⟨1, fun _ => (lo + hi) / 2, fun _ _ => (hi - lo) / 2⟩, Set.ext fun x => ?_⟩
  rw [Real.Zonotope.mem_toSet_iff, hmem]
  constructor
  · rintro ⟨β, hβ, hx⟩
    have := abs_le.mp (hβ 0)
    rw [hx 0]
    simp only [Fin.sum_univ_one]
    exact ⟨by nlinarith, by nlinarith⟩
  -- the factor of a point, zero for an interval of one point
  · intro hx
    rcases hle.eq_or_lt with h | h
    · refine ⟨fun _ => 0, by simp, fun i => ?_⟩
      rw [Subsingleton.elim i 0]
      simp only [mul_zero, Finset.sum_const_zero, add_zero]
      linarith [hx.1, hx.2]
    · have hw : 0 < hi - lo := sub_pos.mpr h
      refine ⟨fun _ => (2 * x 0 - (lo + hi)) / (hi - lo), fun _ => ?_, fun i => ?_⟩
      · rw [abs_div, abs_of_pos hw, div_le_one hw]
        exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      · rw [Subsingleton.elim i 0]
        simp only [Fin.sum_univ_one]
        field_simp
        ring

/-- The set is connected and compact. -/
private theorem aux_connected (pZ : PolyZonotope (Vec 𝕋 n)) : -- --- CONCL ---
    IsCompact (InflatedContSet.nominalSet pZ) ∧
      IsConnected (InflatedContSet.nominalSet pZ) := by -- --- PROOF ---
  let box : Set ((Fin pZ.p → ℝ) × (Fin pZ.q → ℝ)) :=
    Set.Icc (fun _ => -1) (fun _ => 1) ×ˢ Set.Icc (fun _ => -1) (fun _ => 1)
  let f : (Fin pZ.p → ℝ) × (Fin pZ.q → ℝ) → Vec ℝ n := fun v i => toReal (pZ.c i)
    + (∑ l, toReal (pZ.G l i) * Real.PolyZonotope.monomial pZ.E v.1 l) +
    ∑ j, toReal (pZ.GI j i) * v.2 j
  have hf : Continuous f := by
    unfold f Real.PolyZonotope.monomial
    fun_prop
  -- the set is its image
  have hS : InflatedContSet.nominalSet pZ = f '' box := by
    ext x
    rw [PolyZonotope.mem_nominalSet_iff]
    constructor
    · rintro ⟨a, β, ha, hβ, hx⟩
      exact ⟨(a, β), ⟨⟨fun k => (abs_le.mp (ha k)).1, fun k => (abs_le.mp (ha k)).2⟩,
        fun j => (abs_le.mp (hβ j)).1, fun j => (abs_le.mp (hβ j)).2⟩, (funext hx).symm⟩
    · rintro ⟨⟨a, β⟩, ⟨ha, hβ⟩, rfl⟩
      exact ⟨a, β, fun k => abs_le.mpr ⟨ha.1 k, ha.2 k⟩, fun j => abs_le.mpr ⟨hβ.1 j, hβ.2 j⟩,
        fun _ => rfl⟩
  have hbox : IsConnected box := by
    refine ⟨⟨(0, 0), ?_⟩, ((convex_Icc _ _).prod (convex_Icc _ _)).isPreconnected⟩
    exact ⟨⟨fun _ => by simp, fun _ => by simp⟩, fun _ => by simp, fun _ => by simp⟩
  rw [hS]
  exact ⟨(isCompact_Icc.prod isCompact_Icc).image hf, hbox.image f hf.continuousOn⟩


-- =======================================  MAIN THEOREM  ======================================= --

theorem PolyZonotope.isPolytope_sound {pZ : PolyZonotope (Vec 𝕋 n)}
    (h : pZ.isPolytope = true) : -- --- CONCL ---
    ∃ Z : Real.Zonotope (Vec ℝ n), Z.toSet = InflatedContSet.nominalSet pZ := by -- --- PROOF ---
  rcases (Bool.or_eq_true _ _).mp h with h1 | h1
  · obtain rfl := of_decide_eq_true h1
    exact aux_line (aux_connected pZ).1 (aux_connected pZ).2
  have hE : ∀ k l m, l = m ∨ pZ.E k l = 0 ∨ pZ.E k m = 0 := fun k l m => by
    have := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h1 k
      (List.mem_finRange k)) l (List.mem_finRange l)) m (List.mem_finRange m)
    exact of_decide_eq_true this
  -- the middles moved to the center, the generators by the half widths
  let r : Fin pZ.h → ℝ × ℝ := fun l => aux_range (pZ.E · l)
  refine ⟨⟨pZ.h + pZ.q, fun i => toReal (pZ.c i) + ∑ l, toReal (pZ.G l i) * (r l).1,
    Fin.addCases (fun l i => toReal (pZ.G l i) * (r l).2) fun j i => toReal (pZ.GI j i)⟩,
    Set.ext fun x => ?_⟩
  rw [Real.Zonotope.mem_toSet_iff, PolyZonotope.mem_nominalSet_iff]
  simp only [Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right]
  constructor
  · rintro ⟨β, hβ, hx⟩
    obtain ⟨a, ha, hm⟩ := aux_joint hE fun l => hβ (Fin.castAdd _ l)
    refine ⟨a, fun j => β (Fin.natAdd _ j), ha, fun j => hβ _, fun i => ?_⟩
    rw [hx i, add_assoc, add_assoc, ← add_assoc (∑ l, _), ← Finset.sum_add_distrib]
    simp only [hm, r, mul_add, mul_assoc]
  -- the factor of every monomial
  · rintro ⟨a, β, ha, hβ, hx⟩
    choose t ht hm using fun l => aux_mem (pZ.E · l) ha
    refine ⟨Fin.addCases t β, fun j => ?_, fun i => ?_⟩
    · induction j using Fin.addCases with
      | left l => simpa using ht l
      | right j => simpa using hβ j
    · simp only [Fin.addCases_left, Fin.addCases_right]
      rw [hx i, add_assoc, add_assoc, ← add_assoc (∑ l, _), ← Finset.sum_add_distrib]
      simp only [Real.PolyZonotope.monomial, hm, r, mul_add, mul_assoc]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
