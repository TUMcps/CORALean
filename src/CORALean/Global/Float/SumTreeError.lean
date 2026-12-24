module

public import CORALean.Global.Float.SumTree
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The error of a sum computed in any order

The classical bound with `(1 + u) ^ n - 1` in front of the sum of the magnitudes, for `n` terms,
and `2 n - 1` operations that may underflow.

## Inputs
* `ι` – names of the terms
* `u` – relative error of an operation
* `η` – absolute error of an operation
* `x` – exact terms
* `t` – order of summation
* `v` – computed value

## Hypotheses
* `hu` – the relative error is not negative
* `hη` – the absolute error is not negative
* `h` – the value is computed in that order

## Conclusion
* bound of the error
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float


-- =======================================  MAIN THEOREM  ======================================= --

theorem SumTree.abs_computed_sub_le {ι : Type} {u η : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) {x : ι → ℝ}
    {t : SumTree ι} {v : ℝ} (h : t.IsComputed u η x v) : -- --- CONCL ---
    |v - (t.leaves.map x).sum| ≤ ((1 + u) ^ t.leaves.length - 1) * (t.leaves.map fun i => |x i|).sum
      + (2 * t.leaves.length - 1) * η * (1 + u) ^ t.leaves.length := by -- --- PROOF ---
  have hS : ∀ t : SumTree ι, |(t.leaves.map x).sum| ≤ (t.leaves.map fun i => |x
      i|).sum := fun t => by
    induction t.leaves with
    | nil => simp
    | cons i is ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (abs_add_le _ _).trans (by linarith)
  have hl := SumTree.one_le_length_leaves (ι := ι)
  have hge : ∀ (s : SumTree ι) (k : ℕ), 1 ≤ s.leaves.length → s.leaves.length + 1 ≤ k →
      (1 + u) ^ s.leaves.length * (1 + u) ≤ (1 + u) ^ k := fun s k _ hk => by
    rw [← pow_succ]; exact pow_le_pow_right₀ (by linarith) hk
  -- by induction on the order
  induction h with
  | @leaf i v h =>
    simp only [SumTree.leaves, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.length_cons, List.length_nil, Nat.zero_add, pow_one, Nat.cast_one]
    have := mul_nonneg hη hu
    linarith
  | @node l r a b v _ _ h iha ihb =>
    have h1 := hl l
    have h2 := hl r
    have g1 := hge l (l.leaves.length + r.leaves.length) h1 (by omega)
    have g2 := hge r (l.leaves.length + r.leaves.length) h2 (by omega)
    have s1 := hS l
    have s2 := hS r
    have n1 : (1 : ℝ) ≤ l.leaves.length := by exact_mod_cast h1
    have n2 : (1 : ℝ) ≤ r.leaves.length := by exact_mod_cast h2
    -- names for the sums, the magnitudes and the powers
    simp only [SumTree.leaves, List.map_append, List.sum_append, List.length_append, Nat.cast_add]
    set sl := (l.leaves.map x).sum
    set sr := (r.leaves.map x).sum
    set S₁ := (l.leaves.map fun i => |x i|).sum
    set S₂ := (r.leaves.map fun i => |x i|).sum
    set P := (1 + u) ^ (l.leaves.length + r.leaves.length)
    set P₁ := (1 + u) ^ l.leaves.length
    set P₂ := (1 + u) ^ r.leaves.length
    set m₁ : ℝ := (l.leaves.length : ℝ)
    set m₂ : ℝ := (r.leaves.length : ℝ)
    have hS1 : 0 ≤ S₁ := (abs_nonneg _).trans s1
    have hS2 : 0 ≤ S₂ := (abs_nonneg _).trans s2
    -- the bounds of the names
    have p1 : 1 ≤ P := one_le_pow₀ (by linarith)
    -- the errors of the two parts and of the addition
    have e1 : |v - (sl + sr)| ≤ |v - (a + b)| + |a - sl| + |b - sr| := by
      rw [show v - (sl + sr) = (v - (a + b)) + (a - sl) + (b - sr) by ring]
      exact abs_add_three _ _ _
    have e2 : |a + b| ≤ S₁ + S₂ + |a - sl| + |b - sr| := by
      rw [show a + b = (sl + (a - sl)) + (sr + (b - sr)) by ring]
      refine (abs_add_le _ _).trans ?_
      have := abs_add_le sl (a - sl)
      have := abs_add_le sr (b - sr)
      linarith
    have e3 : |v - (sl + sr)| ≤ u * (S₁ + S₂) + (1 + u) * (|a - sl| + |b - sr|) + η := by
      nlinarith [mul_le_mul_of_nonneg_left e2 hu]
    -- the factor of this addition in front of each part
    have q1 : (1 + u) * |a - sl| ≤ (P - (1 + u)) * S₁ + (2 * m₁ - 1) * η * P := by
      have := mul_le_mul_of_nonneg_left iha (by linarith : 0 ≤ 1 + u)
      have a1 : P₁ * (1 + u) * S₁ ≤ P * S₁ := mul_le_mul_of_nonneg_right g1 hS1
      have a2 : (2 * m₁ - 1) * η * (P₁ * (1 + u)) ≤ (2 * m₁ - 1) * η * P :=
        mul_le_mul_of_nonneg_left g1 (mul_nonneg (by linarith) hη)
      linarith
    have q2 : (1 + u) * |b - sr| ≤ (P - (1 + u)) * S₂ + (2 * m₂ - 1) * η * P := by
      have := mul_le_mul_of_nonneg_left ihb (by linarith : 0 ≤ 1 + u)
      have a1 : P₂ * (1 + u) * S₂ ≤ P * S₂ := mul_le_mul_of_nonneg_right g2 hS2
      have a2 : (2 * m₂ - 1) * η * (P₂ * (1 + u)) ≤ (2 * m₂ - 1) * η * P :=
        mul_le_mul_of_nonneg_left g2 (mul_nonneg (by linarith) hη)
      linarith
    have q3 : η ≤ η * P := le_mul_of_one_le_right hη p1
    linarith

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
