module

public import CORALean.ContDynamics.LinParamSys.Operations.SeriesPowerFloat
public import CORALean.ContSet.Conversion.Float.Theorems.ZonotopeMatIntervalContains

@[expose] public section

/-!
# A member of a power's set lies in its box

## Inputs
* `zonoPowers` – powers as matrix zonotopes
* `intPowers` – powers as interval matrices
* `P` – sets of the powers
* `k` – order
* `N` – member

## Hypotheses
* `hz` – the sets of the zonotope powers
* `hi` – the sets of the interval powers
* `h1` – order positive
* `hk` – order within the series
* `hN` – member of the set

## Conclusion
* the member lies in the box of the power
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

theorem LinParamSys.mem_seriesPower {zonoPowers : List (Zonotope (Mat 𝕋 n n))}
    {intPowers : List (Interval (Mat 𝕋 n n))} {P : ℕ → Set (Mat ℝ n n)}
    (hz : ∀ (k : ℕ) (hk : k < zonoPowers.length), P (k + 1) = zonoPowers[k].toSet)
    (hi : ∀ (k : ℕ) (hk : k < intPowers.length),
      P (zonoPowers.length + k + 1) = intPowers[k].toSet)
    {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ zonoPowers.length + intPowers.length) {N : Mat ℝ n n}
    (hN : N ∈ P k) : -- --- CONCL ---
    N ∈ (LinParamSys.seriesPower zonoPowers intPowers k).toSet := by -- --- PROOF ---
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one.mpr h1
  unfold LinParamSys.seriesPower
  rcases Nat.lt_or_ge j zonoPowers.length with h | h
  · rw [hz j h] at hN
    rw [if_pos (show j + 1 ≤ zonoPowers.length by omega), Nat.add_sub_cancel, List.getD,
      List.getElem?_eq_getElem h, Option.getD_some]
    exact Zonotope.matInterval_contains _ hN
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
    have hi' : i < intPowers.length := by omega
    rw [hi i hi'] at hN
    rw [if_neg (show ¬ zonoPowers.length + i + 1 ≤ zonoPowers.length by omega),
      show zonoPowers.length + i + 1 - zonoPowers.length - 1 = i by omega, List.getD,
      List.getElem?_eq_getElem hi', Option.getD_some]
    exact hN

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
