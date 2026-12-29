module

public import CORALean.ContSet.SpectraShadow.Float.Operations.ZonotopeCertified
public import CORALean.ContSet.SpectraShadow.Float.Theorems.SupportCertifiedOuter
public import CORALean.ContSet.SpectraShadow.Float.Theorems.MemNominalSet
public import CORALean.Global.LinProg.ExactOfHost
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The certified zonotope around a polytopic shadow holds it

A variable in its range is `mid + rad ξ` with `|ξ| ≤ 1`; what is left of the point after the rounded
center and generators is at most the last generator of its coordinate.

## Inputs
* `S` – spectrahedral shadow
* `H` – the rows of its inequality
* `Y` – the dual matrices, for the variable `l` upward at `2l`, downward at `2l + 1`

## Hypotheses
* none

## Conclusion
* the zonotope, where there is one, holds every point of the shadow
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   29-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A number at most `r` from `m` is `m + r ξ`. -/
private theorem SpectraShadow.aux_factor {m r t : ℝ} (h : |t - m| ≤ r) : -- --- CONCL ---
    ∃ ξ : ℝ, |ξ| ≤ 1 ∧ t = m + r * ξ := by -- --- PROOF ---
  rcases eq_or_lt_of_le ((abs_nonneg _).trans h) with h0 | h0
  · refine ⟨0, by simp, ?_⟩
    rw [← h0] at h
    linarith [abs_nonpos_iff.mp h]
  · refine ⟨(t - m) / r, ?_, by field_simp; ring⟩
    rw [abs_div, abs_of_pos h0, div_le_one h0]
    exact h

/-- The range of a variable holds it, or a number that moves the point as much. -/
private theorem SpectraShadow.aux_range {S : SpectraShadow 𝕋 (Vec 𝕋 n)} {H : HalfspaceRows 𝕋}
    {Y : ℕ → Option (Array (Array ℚ))} {l : Fin S.m} {p : ℚ × ℚ}
    (h : S.step_range H Y l = some p) {β : Fin S.m → ℝ}
    (hβ : (toRealMat S.A₀ + ∑ l, β l • toRealMat (S.A l)).PosSemidef) : -- --- CONCL ---
    ∃ t : ℝ, |t - p.1| ≤ p.2 ∧
      ∀ i, toReal (S.G l i) * β l = toReal (S.G l i) * t := by -- --- PROOF ---
  unfold SpectraShadow.step_range at h
  split_ifs at h with hz
  · simp only [Option.some.injEq] at h
    refine ⟨0, by simp [← h], fun i => ?_⟩
    rw [← ToRat.toReal_toRat, hz i]
    simp
  split at h
  swap
  · simp at h
  rename_i q r hq hr
  split at h
  swap
  · simp at h
  rename_i a b ha hb
  simp only [Option.some.injEq] at h
  -- the variables are a point of their shadow
  have hmem : β ∈ InflatedContSet.nominalSet S.step_variables :=
    SpectraShadow.mem_nominalSet_iff.mpr ⟨β, hβ, fun i => by
      simp [SpectraShadow.step_variables, toReal_zero, apply_ite, toReal_one]⟩
  have hsum : ∀ s : 𝕋, ∑ i, toReal ((Pi.single l s : Vec 𝕋 S.m) i) * β i = toReal s * β l :=
    fun s => by
      rw [Finset.sum_eq_single l (fun k _ hk => by
        rw [Pi.single_eq_of_ne hk]
        exact (congrArg (· * β k) toReal_zero).trans (zero_mul _)) (by simp), Pi.single_eq_same]
  have h1 := (SpectraShadow.supportCertified_outer hq).1 a ha β hmem
  have h2 := (SpectraShadow.supportCertified_outer hr).1 b hb β hmem
  erw [hsum] at h1 h2
  rw [toReal_one] at h1
  rw [toReal_neg, toReal_one] at h2
  refine ⟨β l, ?_, fun i => rfl⟩
  rw [← h]
  push_cast
  rw [ToRat.toReal_toRat, ToRat.toReal_toRat]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The point of the rounded zonotope with the factors `ξ` of the variables and `ζ` of the
coordinates. -/
private theorem SpectraShadow.aux_point {m : ℕ} {c' e : Array 𝕋} {G' : Array (Array 𝕋)} {i : Fin n}
    (hG : (G'.getD i #[]).size = m) (ξ : Fin m → ℝ) (ζ : Fin n → ℝ) : -- --- CONCL ---
    (HostConZonotope.exact (𝕋 := 𝕋)
      { n, m := m + n, c := c', A := #[], b := #[], G := Array.ofFn fun i : Fin n =>
        G'.getD i #[] ++ Array.ofFn fun k : Fin n => if k = i then e.getD i zero else zero }).point
        (Fin.addCases ξ ζ) i = toReal (c'.getD i zero) +
          ∑ l : Fin m, toReal ((G'.getD i #[]).getD l zero) * ξ l +
            toReal (e.getD i zero) * ζ i := by -- --- PROOF ---
  have hz : ToRat.toRat (zero : 𝕋) = 0 := by
    have := ToRat.toReal_toRat (zero : 𝕋)
    rw [toReal_zero] at this
    exact_mod_cast this
  -- a stored entry, zero where missing
  have hread : ∀ (v : Array 𝕋) (l : ℕ),
      (((v.map ToRat.toRat).getD l 0 : ℚ) : ℝ) = toReal (v.getD l zero) := fun v l => by
    rw [← ToRat.toReal_toRat]
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
    cases v[l]? <;> simp [hz]
  refine (congrArg _ (Fin.sum_univ_add (a := m) (b := n) _)).trans ((add_assoc _ _ _).symm.trans ?_)
  refine congrArg₂ _ (congrArg₂ _ (hread c' i) (Finset.sum_congr rfl fun l _ => ?_)) ?_
  · have hl : (l : ℕ) < (G'.getD (i : ℕ) #[]).size := by rw [hG]; exact l.isLt
    refine congrArg₂ _ ?_ (Fin.addCases_left l)
    rw [← ToRat.toReal_toRat]
    simp only [Array.getD_eq_getD_getElem?] at hl
    simp [ExactConZonotope.entry, HostConZonotope.exact, Array.getElem?_append_left, hl]
  -- the generators of the coordinates
  · rw [Finset.sum_eq_single i]
    · simp [HostConZonotope.exact, ExactConZonotope.entry, ← hG,
        ToRat.toReal_toRat]
    · intro k _ hk
      simp [HostConZonotope.exact, ExactConZonotope.entry, ← hG, hk, hz]
    · simp


-- =======================================  MAIN THEOREM  ======================================= --

theorem SpectraShadow.zonotopeCertified_outer {S : SpectraShadow 𝕋 (Vec 𝕋 n)}
    {H : HalfspaceRows 𝕋} {Y : ℕ → Option (Array (Array ℚ))} : -- --- CONCL ---
    ∀ Z ∈ S.zonotopeCertified H Y, ∃ hn : Z.n = n, ∀ x ∈ InflatedContSet.nominalSet S,
      (fun i => x (Fin.cast hn i)) ∈ Z.exact.toSet := by -- --- PROOF ---
  intro Z h
  rw [Option.mem_def] at h
  unfold SpectraShadow.zonotopeCertified at h
  split_ifs at h with hrows
  extract_lets ranges mid rad c g c' G' off e at h
  split_ifs at h with hranges hoff
  simp only [Option.some.injEq] at h
  subst h
  refine ⟨rfl, fun x hx => ?_⟩
  obtain ⟨β, hβ, hxβ⟩ := SpectraShadow.mem_nominalSet_iff.mp hx
  -- every variable by its factor
  have hfac : ∀ l, ∃ ξ : ℝ, |ξ| ≤ 1 ∧ ∀ i,
      toReal (S.G l i) * β l = toReal (S.G l i) * (mid l + rad l * ξ) := fun l => by
    have hsome : (S.step_range H Y l).isSome := by
      have hall : ranges.all Option.isSome = true := by
        cases hr : ranges.all Option.isSome
        · exact absurd (by rw [hr]; rfl) hranges
        · rfl
      have := Array.all_eq_true.mp hall l (by simp [ranges])
      simpa [ranges] using this
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨t, ht, htG⟩ := SpectraShadow.aux_range hp hβ
    have hmr : mid l = p.1 ∧ rad l = p.2 := by simp [mid, rad, ranges, hp]
    obtain ⟨ξ, hξ, he⟩ := SpectraShadow.aux_factor ht
    exact ⟨ξ, hξ, fun i => by rw [htG i, hmr.1, hmr.2, ← he]⟩
  choose ξ hξ hξG using hfac
  -- what is left after the rounded center and generators
  set δ : Fin n → ℝ := fun i => x i - toReal (c'.getD i zero) -
    ∑ l : Fin S.m, toReal ((G'.getD i #[]).getD l zero) * ξ l with hδ
  have hδe : ∀ i, |δ i| ≤ toReal (e.getD i zero) := fun i => by
    have h1 : δ i = ((c i : ℚ) - toReal (c'.getD i zero)) +
        ∑ l : Fin S.m, ((g i l : ℚ) - toReal ((G'.getD i #[]).getD l zero)) * ξ l := by
      rw [hδ]
      simp only [hxβ i, hξG, c, g, sub_mul, Finset.sum_sub_distrib, mul_add, Finset.sum_add_distrib]
      push_cast
      simp only [ToRat.toReal_toRat, mul_assoc]
      ring
    -- each summand by the rounding of its coefficient
    have h2 : |δ i| ≤ ((off i : ℚ) : ℝ) := by
      rw [h1]
      refine (abs_add_le _ _).trans ?_
      simp only [off]
      push_cast
      simp only [ToRat.toReal_toRat]
      refine add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun l _ => ?_))
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hξ l)
    refine h2.trans ?_
    rw [← ToRat.toReal_toRat]
    exact_mod_cast hoff i
  have hfac : ∀ i, ∃ ζ : ℝ, |ζ| ≤ 1 ∧ δ i = toReal (e.getD i zero) * ζ := fun i => by
    obtain ⟨ζ, hζ, he⟩ := SpectraShadow.aux_factor (m := 0) (by simpa using hδe i)
    exact ⟨ζ, hζ, by simpa using he⟩
  choose ζ hζ hζe using hfac
  -- the factors of the point
  refine ⟨Fin.addCases ξ ζ, ⟨fun j => ?_, fun k hk => by simp [HostConZonotope.exact] at hk⟩, ?_⟩
  · refine Fin.addCases (fun l => ?_) (fun k => ?_) j
    · simpa using hξ l
    · simpa using hζ k
  · refine funext fun (i : Fin n) => (SpectraShadow.aux_point (by simp [G']) ξ ζ).trans ?_
    have hi := hζe i
    simp only [hδ] at hi
    show _ = x i
    linarith

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
