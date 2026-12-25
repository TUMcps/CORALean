module

public import CORALean.ContDynamics.LinParamSys.Operations.SeriesPowerFloat
public import CORALean.ContSet.Zonotope.Float.Theorems.Convex
public import CORALean.ContSet.Zonotope.Float.Theorems.Basic
public import CORALean.ContSet.Interval.Float.Theorems.Basic
public import CORALean.ContSet.Interval.Real.Theorems.IsCompact
public import CORALean.ContSet.Conversion.Float.Theorems.ZonotopeMatIntervalContains

@[expose] public section

/-!
# The sets of the powers of a series

The powers of a series as closed convex sets, `P 0 = {1}` and `P k` the zonotope or the interval
matrix of the `k`-th power, which hold the products of `k` matrices where the powers do, and whose
members lie in the box `LinParamSys.seriesPower`.

## Inputs
* `zonoPowers` – matrix-zonotope powers
* `intPowers` – interval powers

## Hypotheses
* none

## Conclusion
* the sets, closed and convex, equal to those of the powers
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       25-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic Matrix ContSet ContSetLike

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinParamSys.exists_seriesPowerSets (zonoPowers : List (Zonotope (Mat 𝕋 n n)))
    (intPowers : List (Interval (Mat 𝕋 n n))) : -- --- CONCL ---
    ∃ P : ℕ → Set (Mat ℝ n n), (∀ k, Convex ℝ (P k) ∧ IsClosed (P k)) ∧ P 0 = {1} ∧
      (∀ (k : ℕ) (hk : k < zonoPowers.length), P (k + 1) = zonoPowers[k].toSet) ∧
      (∀ (k : ℕ) (hk : k < intPowers.length),
        P (zonoPowers.length + k + 1) = intPowers[k].toSet) ∧
      ∀ B : ℝ → Mat ℝ n n,
        (∀ (k : ℕ) (hk : k < zonoPowers.length) (s : List ℝ), s.length = k + 1 →
          (s.map B).prod ∈ zonoPowers[k].toSet) →
        (∀ (k : ℕ) (hk : k < intPowers.length) (s : List ℝ),
          s.length = zonoPowers.length + k + 1 → (s.map B).prod ∈ intPowers[k].toSet) →
        ∀ k, 0 < k → k ≤ zonoPowers.length + intPowers.length → ∀ s : List ℝ, s.length = k →
          (s.map B).prod ∈ P k := by -- --- PROOF ---
  set P : ℕ → Set (Mat ℝ n n) := fun k =>
    if k = 0 then {1} else
    if k - 1 < zonoPowers.length then (zonoPowers[k - 1]?.elim ∅ fun Z => Z.toSet)
    else (intPowers[k - 1 - zonoPowers.length]?.elim ∅ fun I => I.toSet) with hP
  have hz : ∀ (k : ℕ) (hk : k < zonoPowers.length), P (k + 1) = zonoPowers[k].toSet := by
    intro k hk
    simp only [hP, if_neg (Nat.succ_ne_zero k), Nat.add_sub_cancel, if_pos hk,
      List.getElem?_eq_getElem hk, Option.elim]
  have hi : ∀ (k : ℕ) (hk : k < intPowers.length),
      P (zonoPowers.length + k + 1) = intPowers[k].toSet := by
    intro k hk
    simp only [hP, if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel,
      if_neg (show ¬ zonoPowers.length + k < zonoPowers.length by omega),
      Nat.add_sub_cancel_left, List.getElem?_eq_getElem hk, Option.elim]
  -- closed and convex, and the products by the two lists
  refine ⟨P, fun k => ?_, by simp only [hP, if_pos], hz, hi, fun B hZ hI k hk0 hk s hs => ?_⟩
  · simp only [hP]
    split_ifs
    · exact ⟨convex_singleton _, isClosed_singleton⟩
    · cases zonoPowers[k - 1]? with
      | none => exact ⟨convex_empty, isClosed_empty⟩
      | some Z => exact ⟨Zonotope.convex_toSet _, (Zonotope.isCompact_toSet_mat _).isClosed⟩
    · cases intPowers[k - 1 - zonoPowers.length]? with
      | none => exact ⟨convex_empty, isClosed_empty⟩
      | some I => exact ⟨Interval.convex_toSet _,
          (CORALean.Real.Interval.isCompact_toSet_mat _).isClosed⟩
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one.mpr hk0
    rcases Nat.lt_or_ge j zonoPowers.length with h | h
    · rw [hz j h]
      exact hZ j h s hs
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [hi i (by omega)]
      exact hI i (by omega) s hs

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
