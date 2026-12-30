module

public import CORALean.Global.Float.SumTreeComputedLe
public import CORALean.Global.Float.SumTreeLeRelaxed
public import CORALean.Global.Float.SumTreeOutwardError
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# The stored image of a set under an activation's line holds the exact one

An activation stays within `δ` of the line `a z + o` on the bounds of its input. The set
`{c + G β + p : |β| ≤ 1, |p| ≤ ρ}` goes through the line in floating point; raised by the outward
error of the sizes `|a| m + |o| + δ`, the radius of the stored image holds every value of the
activation: it differs from `c' + G' β`, with the same `β`, by at most `ρ'`. This is one neuron.

## Inputs
* `u` – relative error of an operation
* `η` – absolute error of an operation, the least normal number
* `q` – number of generators
* `a` – slope of the line
* `o` – offset of the line
* `δ` – distance of the activation from the line
* `c` – center
* `ρ` – radius
* `m` – size of the values in the set
* `G` – generators
* `sc` – order of the center's sum
* `sρ` – order of the radius' sum
* `sM` – order of the sizes' sum
* `c'` – computed center
* `d` – computed radius before it is raised
* `M` – computed sizes
* `e` – computed error
* `ρ'` – computed raised radius
* `G'` – computed generators
* `β` – factors
* `z` – point of the set
* `y` – value of the activation

## Hypotheses
* `hu` – the relative error is not negative
* `hη` – the absolute error is not negative
* `hk` – the set has few enough generators for the formula
* `hδ` – the distance is not negative
* `hρ` – the radius is not negative
* `hm` – the size bounds the values in the set
* `hsc` – the center sums its product and the offset
* `hsρ` – the radius sums its product and the distance
* `hsM` – the sizes sum the product, the offset and the distance
* `hc` – the center is computed
* `hG` – the generators are computed
* `hd` – the radius is computed
* `hM` – the sizes are computed
* `he` – `e` is `2 (k + 4) u M + 4 N η` with `k = q + 6` and `N = 3 q + 6`, up to its own rounding
  and a flush to zero
* `hM0` – the computed sizes are not negative
* `hρ'` – `ρ'` is `d + e`, rounded
* `hβ` – the factors are in `[-1, 1]`
* `hz` – the point is within the radius of `c + G β`
* `hy` – the activation is within the distance of the line

## Conclusion
* the value is within the raised radius of `c' + G' β`
-/

-- Authors:       Claude Opus 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The value from the exact line and from the computed one. -/
private theorem aux_value {q : ℕ} {a o δ c ρ z y c' : ℝ} {G G' β : Fin q → ℝ}
    (hβ : ∀ l, |β l| ≤ 1) (hz : |z - (c + ∑ l, G l * β l)| ≤ ρ) (hy : |y -
      (a * z + o)| ≤ δ) : -- --- CONCL ---
    |y - (c' + ∑ l, G' l * β l)|
      ≤ |a| * ρ + δ + (|c' - (a * c + o)| + ∑ l, |G' l - a * G l|) := by -- --- PROOF ---
  have h : y - (c' + ∑ l, G' l * β l) = (y - (a * z + o)) + a * (z - (c + ∑ l, G l * β l))
      + (-(c' - (a * c + o)) + ∑ l, -(G' l - a * G l) * β l) := by
    simp only [neg_mul, sub_mul, Finset.sum_neg_distrib, Finset.sum_sub_distrib, mul_assoc,
      ← Finset.mul_sum]
    ring
  -- the factors do not raise the errors of the generators
  have h1 : |∑ l, -(G' l - a * G l) * β l| ≤ ∑ l, |G' l - a * G l| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [abs_mul, abs_neg]
    exact mul_le_of_le_one_right (abs_nonneg _) (hβ l)
  have h2 : |a * (z - (c + ∑ l, G l * β l))| ≤ |a| * ρ := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)
  rw [h]
  refine (abs_add_three _ _ _).trans ?_
  have h3 := abs_add_le (-(c' - (a * c + o))) (∑ l, -(G' l - a * G l) * β l)
  rw [abs_neg] at h3
  linarith


-- =======================================  MAIN THEOREM  ======================================= --

theorem outwardLine_holds {u η : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) {q : ℕ}
    (hk : (((q + 6 : ℕ) : ℝ) + 4) * u ≤ 1 / 1024) {a o δ c ρ m : ℝ} {G : Fin q → ℝ} (hδ : 0 ≤ δ)
    (hρ : 0 ≤ ρ) (hm : |c| + (∑ l, |G l|) + ρ ≤ m) {sc sρ : SumTree (Fin 2)} {sM : SumTree (Fin 3)}
    (hsc : sc.leaves.Perm [0, 1]) (hsρ : sρ.leaves.Perm [0, 1]) (hsM : sM.leaves.Perm [0, 1, 2])
    {c' d M e ρ' : ℝ} {G' : Fin q → ℝ} (hc : sc.IsComputed u η ![a * c, o] c')
    (hG : ∀ l, |G' l - a * G l| ≤ u * |a * G l| + η) (hd : sρ.IsComputed u η ![|a| * ρ, δ] d)
    (hM : sM.IsComputed u η ![|a| * m, |o|, δ] M)
    (he : 1023 / 1024 * (2 * (((q + 6 : ℕ) : ℝ) + 4) * u * M + 4 * ((3 * q + 6 : ℕ) : ℝ) * η) - η
      ≤ e) (hM0 : 0 ≤ M) (hρ' : |ρ' - (d + e)| ≤ u * |d + e| + η) {β : Fin q → ℝ}
    (hβ : ∀ l, |β l| ≤ 1) {z y : ℝ} (hz : |z - (c + ∑ l, G l * β l)| ≤ ρ)
    (hy : |y -
      (a * z + o)| ≤ δ) : -- --- CONCL ---
    |y - (c' + ∑ l, G' l * β l)| ≤ ρ' := by -- --- PROOF ---
  -- the sums as one family: the center, the radius and the generators
  let x : Option (Option (Fin q)) → Fin 2 → ℝ
    | none => ![a * c, o] | some none => ![|a| * ρ, δ] | some (some l) => ![a * G l, 0]
  let s : Option (Option (Fin q)) → SumTree (Fin 2)
    | none => sc | some none => sρ | some (some _) => .leaf 0
  let v : Option (Option (Fin q)) → ℝ | none => c' | some none => d | some (some l) => G' l
  have hv : ∀ i, (s i).IsComputed u η (x i) (v i)
    | none => hc | some none => hd | some (some l) => .leaf (hG l)
  have l1 : sc.leaves.length = 2 := hsc.length_eq
  have l2 : sρ.leaves.length = 2 := hsρ.length_eq
  have l3 : sM.leaves.length = 3 := hsM.length_eq
  have hlen : ∀ i, (s i).leaves.length ≤ q + 6
    | none => by simp only [s]; omega
    | some none => by simp only [s]; omega
    | some (some l) => by simp only [s, SumTree.leaves, List.length_singleton]; omega
  have hN : ∑ i, (s i).leaves.length ≤ 3 * q + 6 := by
    rw [Fintype.sum_option, Fintype.sum_option]
    simp only [s, l1, l2, SumTree.leaves, List.length_singleton, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  -- the sums of two and of three terms, in any order
  have two : ∀ {t : SumTree (Fin 2)}, t.leaves.Perm [0, 1] → ∀ f : Fin 2 → ℝ,
      (t.leaves.map f).sum = f 0 + f 1 := fun h f => by simp [(h.map f).sum_eq]
  have hY : (sM.leaves.map ![|a| * m, |o|, δ]).sum = |a| * m + |o| + δ := by
    simp [(hsM.map _).sum_eq, add_assoc]
  have hm0 : 0 ≤ m := le_trans
    (add_nonneg (add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)) hρ) hm
  have hpos : ∀ i, 0 ≤ (![|a| * m, |o|, δ] : Fin 3 → ℝ) i
    | 0 => mul_nonneg (abs_nonneg _) hm0
    | 1 => abs_nonneg _
    | 2 => hδ
  -- their sizes are bounded by those of the values
  have hS : ∑ i, ((s i).leaves.map fun j => |x i j|).sum
      ≤ (sM.leaves.map ![|a| * m, |o|, δ]).sum := by
    rw [hY, Fintype.sum_option, Fintype.sum_option]
    simp only [s, x, two hsc, two hsρ, SumTree.leaves, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Matrix.cons_val_zero, Matrix.cons_val_one, abs_mul, abs_abs, abs_of_nonneg hρ,
      abs_of_nonneg hδ, add_zero, ← Finset.mul_sum]
    have := mul_le_mul_of_nonneg_left hm (abs_nonneg a)
    linarith
  -- the computed radius is of the size of the computed sizes
  have hu1 : ∀ i : ℕ, i ≤ 3 → (i : ℝ) * u ≤ 1 / 1024 := fun i hi =>
    (mul_le_mul_of_nonneg_right (by
      have : (i : ℝ) ≤ 3 := by exact_mod_cast hi
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) q]) hu).trans hk
  have hdM := SumTree.abs_computed_le_two_mul (N := 3 * q + 6) hu hη hd hM hpos
    (hu1 _ (by omega)) (hu1 _ (by omega)) (by omega) (by omega) hM0
    (sM.le_relaxed hpos (by positivity) (by
      rw [hY, two hsρ]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, abs_mul, abs_abs, abs_of_nonneg hρ,
        abs_of_nonneg hδ]
      have h1 : ρ ≤ m := (le_add_of_nonneg_left
        (add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _))).trans hm
      have := mul_le_mul_of_nonneg_left h1 (abs_nonneg a)
      linarith [abs_nonneg o]))
  -- the raised radius pays for the rounding of all sums
  have key := SumTree.add_sum_abs_computed_sub_le hu hη hk hv hlen hN (by omega) hM hpos
    (by omega) (by omega) (sM.le_relaxed hpos (by positivity) hS) he hM0 hdM hρ'
  rw [Fintype.sum_option, Fintype.sum_option] at key
  simp only [s, v, x, two hsc, two hsρ, SumTree.leaves, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero] at key
  have h1 := aux_value (c' := c') (G' := G') hβ hz hy
  have h2 := (abs_le.1 (le_refl |d - (|a| * ρ + δ)|)).1
  linarith

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
