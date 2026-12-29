module

public import CORALean.ContSet.SpectraShadow.Float.Operations.InteriorCertified
public import CORALean.ContSet.SpectraShadow.Float.Theorems.LmiHoldsSound
public import CORALean.ContSet.SpectraShadow.Float.Theorems.MemNominalSet
public import CORALean.ContSet.SpectraShadow.Float.Theorems.Convex
public import Mathlib.Topology.Algebra.Order.Group
public import Mathlib.Analysis.Convex.Combination

@[expose] public section

/-!
# A shadow proved to have an interior point has one

## Inputs
* `S` – spectrahedral shadow
* `H` – the linear rows of its inequality
* `guess` – the solver's variables
* `tol` – the thickness that is refused

## Hypotheses
* `h` – the answer is `true`

## Conclusion
* the shadow has an interior point
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A convex set that holds `x` and `x ± ε eᵢ` for every `i` has `x` in its interior. -/
private theorem SpectraShadow.aux_cross {A : Set (Fin n → ℝ)} (hA : Convex ℝ A) {x : Fin n → ℝ}
    {ε : ℝ} (hε : 0 < ε) (hx : x ∈ A) (hp : ∀ i, x + Pi.single i ε ∈ A)
    (hm : ∀ i, x - Pi.single i ε ∈ A) : -- --- CONCL ---
    x ∈ interior A := by -- --- PROOF ---
  refine mem_interior.mpr ⟨{y | ∑ i, |y i - x i| < ε}, fun y hy => ?_, ?_, by simpa using hε⟩
  · have hy : ∑ i, |y i - x i| < ε := hy
    -- `y` is a mean of `x` and the points on the side of `y` along every axis
    set w : Option (Fin n) → ℝ := fun o =>
      o.elim (1 - ∑ i, |y i - x i| / ε) fun i => |y i - x i| / ε
    set z : Option (Fin n) → Fin n → ℝ := fun o => o.elim x fun i =>
      if 0 ≤ y i - x i then x + Pi.single i ε else x - Pi.single i ε
    have hw : ∀ o ∈ Finset.univ, 0 ≤ w o := fun o _ => by
      cases o with
      | none =>
        have : ∑ i, |y i - x i| / ε ≤ 1 := by
          rw [← Finset.sum_div, div_le_one hε]
          exact hy.le
        simpa [w] using this
      | some i => exact div_nonneg (abs_nonneg _) hε.le
    -- the weights add up to one
    have h1 : ∑ o, w o = 1 := by
      rw [Fintype.sum_option]
      simp [w]
    have hz : ∀ o ∈ Finset.univ, z o ∈ A := fun o _ => by
      cases o with
      | none => exact hx
      | some i =>
        simp only [z, Option.elim_some]
        split_ifs
        exacts [hp i, hm i]
    have := hA.sum_mem hw h1 hz
    -- the mean is `y`, coordinate by coordinate
    convert this using 1
    funext k
    rw [Finset.sum_apply, Fintype.sum_option]
    have hs : ∀ i, (w (some i) • z (some i)) k =
        |y i - x i| / ε * x k + if i = k then y k - x k else 0 := fun i => by
      simp only [w, z, Option.elim_some, Pi.smul_apply, smul_eq_mul]
      by_cases hik : i = k
      -- on the axis itself, by the side
      · subst hik
        rw [if_pos rfl]
        by_cases h0 : 0 ≤ y i - x i
        · rw [if_pos h0, abs_of_nonneg h0]
          simp only [Pi.add_apply, Pi.single_eq_same]
          field_simp
        · rw [if_neg h0, abs_of_neg (not_le.mp h0)]
          simp only [Pi.sub_apply, Pi.single_eq_same]
          field_simp
          ring
      · have : (Pi.single i ε : Fin n → ℝ) k = 0 := Pi.single_eq_of_ne (Ne.symm hik) _
        rw [if_neg hik]
        split_ifs <;> simp [this]
    simp only [hs, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      ← Finset.sum_mul]
    simp only [w, z, Option.elim_none, Pi.smul_apply, smul_eq_mul]
    ring
  · exact isOpen_lt (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).sub continuous_const).abs) continuous_const


-- =======================================  MAIN THEOREM  ======================================= --

theorem SpectraShadow.interiorCertified_sound {S : SpectraShadow 𝕋 (Vec 𝕋 n)} {H : HalfspaceRows 𝕋}
    {guess : Array 𝕋} {tol : 𝕋} (h : S.interiorCertified H guess tol = true) : -- --- CONCL ---
    (interior (InflatedContSet.nominalSet S)).Nonempty := by -- --- PROOF ---
  simp only [SpectraShadow.interiorCertified, Bool.and_eq_true, List.all_eq_true,
    List.mem_finRange, true_implies, decide_eq_true_eq] at h
  obtain ⟨⟨hε, hβ⟩, hd⟩ := h
  generalize repairRows H 0 (guess.map ToRat.toRat) = y at hβ hd
  set ε := ToRat.toRat tol
  -- a solution of the inequality gives a point
  have hmem : ∀ γ : Fin S.m → ℚ, S.lmiHolds γ = true →
      (fun i => toReal (S.c i) + ∑ l, toReal (S.G l i) * (γ l : ℝ)) ∈
        InflatedContSet.nominalSet S := fun γ hγ =>
    SpectraShadow.mem_nominalSet_iff.mpr ⟨_, SpectraShadow.lmiHolds_sound hγ, fun i => rfl⟩
  -- a step along a direction moves the point along its axis
  have hstep : ∀ (i k : Fin n), ∑ l, toReal (S.G l k) * (((S.step_axis H i).getD l 0 : ℚ) : ℝ) =
      if k = i then 1 else 0 := fun i k => by
    have := (hd i).1.1 k
    rw [← Rat.cast_inj (α := ℝ)] at this
    push_cast at this
    simp only [ToRat.toReal_toRat] at this
    rw [this]
    split_ifs <;> simp
  -- the steps both ways, by `aux_cross`
  refine ⟨_, SpectraShadow.aux_cross (InflatedContSet.nominal S).convex_toSet (ε := ε)
    (by exact_mod_cast hε) (hmem _ hβ) (fun i => ?_) fun i => ?_⟩
  · refine Eq.mp (congrArg (· ∈ InflatedContSet.nominalSet S) ?_) (hmem _ (hd i).1.2)
    funext k
    have h1 := hstep i k
    push_cast
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, mul_left_comm _ (ε : ℝ),
      ← Finset.mul_sum, h1, Pi.single_apply]
    split_ifs <;> ring
  · refine Eq.mp (congrArg (· ∈ InflatedContSet.nominalSet S) ?_) (hmem _ (hd i).2)
    funext k
    have h1 := hstep i k
    push_cast
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, mul_left_comm _ (ε : ℝ),
      ← Finset.mul_sum, h1, Pi.single_apply]
    split_ifs <;> ring

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
