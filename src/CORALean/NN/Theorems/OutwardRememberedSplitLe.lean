module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The offset of a remembered split is at least the exact one

A split that a child remembers is a row with the offset `f + ρ`, where `ρ` is the radius of the
neuron's input. The radius is raised by the outward error of the sizes before it is added, and this
pays for both additions.

## Inputs
* `u` – relative error of an operation
* `η` – absolute error of an operation, the least normal number
* `f` – offset of the split
* `o` – size of the offsets
* `ρ` – radius
* `M` – computed sizes
* `e` – computed error
* `ρ'` – computed raised radius
* `d` – computed offset of the row

## Hypotheses
* `hu` – the relative error is not negative
* `hu1` – the relative error is small
* `hη` – the absolute error is not negative
* `hρ` – the radius is not negative
* `hf` – the size bounds the offset
* `hM` – `M` is rounded
* `he` – `e` is `2 (3 + 4) u M + 12 η`, up to its own rounding and a flush to zero
* `hρ'` – `ρ'` is `ρ + e`, rounded
* `hd` – `d` is rounded

## Conclusion
* the exact offset is at most the computed one
-/

-- Authors:       Claude Opus 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- =======================================  MAIN THEOREM  ======================================= --

theorem outwardRememberedSplit_le {u η : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 4096) (hη : 0 ≤ η)
    {f o ρ M e ρ' d : ℝ} (hρ : 0 ≤ ρ) (hf : |f| ≤ o) (hM : |M - (o + ρ)| ≤ u * |o + ρ| + η)
    (he : 1023 / 1024 * (2 * (3 + 4) * u * M + 4 * 3 * η) - η ≤ e)
    (hρ' : |ρ' - (ρ + e)| ≤ u * |ρ + e| + η)
    (hd : |d - (f + ρ')| ≤ u * |f + ρ'| + η) : -- --- CONCL ---
    f + ρ ≤ d := by -- --- PROOF ---
  have o0 := (abs_nonneg f).trans hf
  have S0 : 0 ≤ o + ρ := by linarith
  rw [abs_of_nonneg S0] at hM
  -- the raise from the computed sizes
  have h1 := mul_le_mul_of_nonneg_right hu1 S0
  have h2 := mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 hM).1] :
    4095 / 4096 * (o + ρ) - η ≤ M) hu
  have h3 := mul_le_mul_of_nonneg_right hu1 hη
  have h4 := mul_nonneg hu S0
  have h5 : 13 * (u * (o + ρ)) + 10 * η ≤ e := by linarith
  have e0 : 0 ≤ e := by linarith
  -- the two additions
  rw [abs_of_nonneg (by linarith : 0 ≤ ρ + e)] at hρ'
  have ue := mul_le_mul_of_nonneg_right hu1 e0
  have q1 := abs_le.1 hρ'
  have h6 : |ρ'| ≤ 2 * ρ + 2 * e + η := by
    have := mul_le_mul_of_nonneg_right hu1 hρ
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h7 := mul_le_mul_of_nonneg_left ((abs_add_le f ρ').trans (add_le_add hf h6)) hu
  have h8 := mul_nonneg hu o0
  have h9 := mul_nonneg hu hρ
  linarith [(abs_le.1 hd).1]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
