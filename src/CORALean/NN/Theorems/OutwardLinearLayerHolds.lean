module

public import CORALean.Global.Float.SumTreeComputedLe
public import CORALean.Global.Float.SumTreeLeRelaxed
public import CORALean.Global.Float.SumTreeOutwardError
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# The stored image of a set under a linear layer holds the exact one

A set `{c + G β + p : |β| ≤ 1, |p| ≤ ρ}` goes through `z ↦ W z + b` in floating point: the center,
every generator and the radius are sums computed to nearest in any order. Raised by the outward
error of the sizes `|W| m + |b|`, the radius of the stored image holds the exact image: the output
differs from `c' + G' β`, with the same `β`, by at most `ρ'`. This is one entry of the layer.

## Inputs
* `u` – relative error of an operation
* `η` – absolute error of an operation, the least normal number
* `n` – number of inputs of the layer
* `q` – number of generators
* `w` – row of the weights
* `c` – center
* `ρ` – radius
* `m` – sizes of the values in the set
* `b` – bias
* `G` – generators
* `sc` – order of the center's sum
* `sρ` – order of the radius' sum
* `sM` – order of the sizes' sum
* `sG` – orders of the generators' sums
* `c'` – computed center
* `d` – computed radius before it is raised
* `M` – computed sizes
* `e` – computed error
* `ρ'` – computed raised radius
* `G'` – computed generators
* `β` – factors
* `z` – point of the set

## Hypotheses
* `hu` – the relative error is not negative
* `hη` – the absolute error is not negative
* `hk` – the layer has few enough terms for the formula
* `hρ` – the radius is not negative
* `hm` – the sizes bound the values in the set
* `hsc` – the center sums all products and the bias
* `hsG` – a generator sums all its products
* `hsρ` – the radius sums all its products
* `hsM` – the sizes sum all products and the bias
* `hc` – the center is computed
* `hG` – the generators are computed
* `hd` – the radius is computed
* `hM` – the sizes are computed
* `hM0` – the computed sizes are not negative
* `he` – `e` is `2 (k + 4) u M + 4 N η` with `k = n + q + 5` and `N = (n + 1) (q + 2)`, up to its
  own rounding and a flush to zero
* `hρ'` – `ρ'` is `d + e`, rounded
* `hβ` – the factors are in `[-1, 1]`
* `hz` – the point is within the radius of `c + G β`

## Conclusion
* the output at the point is within the raised radius of `c' + G' β`
-/

-- Authors:       Claude Opus 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The terms of the center (`none`), the radius (`some none`) and the generators. -/
private def aux_terms {n q : ℕ} (w c ρ : Fin n → ℝ) (b : ℝ) (G : Fin n → Fin q → ℝ) :
    Option (Option (Fin q)) → Option (Fin n) → ℝ
  | none, i => i.elim b fun j => w j * c j
  | some none, i => i.elim 0 fun j => |w j| * ρ j
  | some (some l), i => i.elim 0 fun j => w j * G j l

/-- A sum over all terms, in any order. -/
private theorem aux_sum_all {n : ℕ} {l : List (Option (Fin n))} (h : l.Perm Finset.univ.toList)
    (f : Option (Fin n) → ℝ) :
    (l.map f).sum = f none + ∑ j, f (some j) := by
  rw [(h.map f).sum_eq, Finset.sum_map_toList, Fintype.sum_option]

/-- A sum over the products, in any order. -/
private theorem aux_sum_some {n : ℕ} {l : List (Option (Fin n))}
    (h : l.Perm ((Finset.univ : Finset (Fin n)).toList.map some)) (f : Option (Fin n) → ℝ) :
    (l.map f).sum = ∑ j, f (some j) := by
  rw [(h.map f).sum_eq, List.map_map, ← Finset.sum_map_toList]
  rfl

/-- The output at a point from the exact center, generators and radius. -/
private theorem aux_point {n q : ℕ} {w c ρ z : Fin n → ℝ} {G : Fin n → Fin q → ℝ} {b : ℝ}
    {β : Fin q → ℝ} (hz : ∀ j, |z j - (c j + ∑ l, G j l * β l)| ≤ ρ j) : -- --- CONCL ---
    |((∑ j, w j * z j) + b) - ((b + ∑ j, w j * c j) + ∑ l, (∑ j, w j * G j l) * β l)|
      ≤ ∑ j, |w j| * ρ j := by -- --- PROOF ---
  have h : ((∑ j, w j * z j) + b) - ((b + ∑ j, w j * c j) + ∑ l, (∑ j, w j * G j l) * β l)
      = ∑ j, w j * (z j - (c j + ∑ l, G j l * β l)) := by
    have : ∑ l, (∑ j, w j * G j l) * β l = ∑ j, w j * ∑ l, G j l * β l := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [mul_assoc]
    rw [this]
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  rw [h]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hz j) (abs_nonneg _)

/-- The computed center and generators differ from the exact ones by at most their errors. -/
private theorem aux_errors {q : ℕ} {c₁ c₂ : ℝ} {G₁ G₂ β : Fin q → ℝ} (hβ : ∀ l,
    |β l| ≤ 1) : -- --- CONCL ---
    |(c₁ + ∑ l, G₁ l * β l) - (c₂ + ∑ l, G₂ l * β l)|
      ≤ |c₂ - c₁| + ∑ l, |G₂ l - G₁ l| := by -- --- PROOF ---
  have h : (c₁ + ∑ l, G₁ l * β l) - (c₂ + ∑ l, G₂ l * β l)
      = -(c₂ - c₁) + ∑ l, -(G₂ l - G₁ l) * β l := by
    simp only [neg_mul, sub_mul, Finset.sum_neg_distrib, Finset.sum_sub_distrib]
    ring
  rw [h]
  refine (abs_add_le _ _).trans (add_le_add (abs_neg _).le ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [abs_mul, abs_neg]
  exact mul_le_of_le_one_right (abs_nonneg _) (hβ l)


-- =======================================  MAIN THEOREM  ======================================= --

theorem outwardLinearLayer_holds {u η : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) {n q : ℕ}
    (hk : (((n + q + 5 : ℕ) : ℝ) + 4) * u ≤ 1 / 1024) {w c ρ m : Fin n → ℝ} {b : ℝ}
    {G : Fin n → Fin q → ℝ} (hρ : ∀ j, 0 ≤ ρ j) (hm : ∀ j, |c j| + (∑ l, |G j l|) + ρ j ≤ m j)
    {sc sρ sM : SumTree (Option (Fin n))} {sG : Fin q → SumTree (Option (Fin n))}
    (hsc : sc.leaves.Perm Finset.univ.toList)
    (hsG : ∀ l, (sG l).leaves.Perm ((Finset.univ : Finset (Fin n)).toList.map some))
    (hsρ : sρ.leaves.Perm ((Finset.univ : Finset (Fin n)).toList.map some))
    (hsM : sM.leaves.Perm Finset.univ.toList) {c' d M e ρ' : ℝ} {G' : Fin q → ℝ}
    (hc : sc.IsComputed u η (fun i => i.elim b fun j => w j * c j) c')
    (hG : ∀ l, (sG l).IsComputed u η (fun i => i.elim 0 fun j => w j * G j l) (G' l))
    (hd : sρ.IsComputed u η (fun i => i.elim 0 fun j => |w j| * ρ j) d)
    (hM : sM.IsComputed u η (fun i => i.elim |b| fun j => |w j| * m j) M)
    (hM0 : 0 ≤ M)
    (he : 1023 / 1024 * (2 * (((n + q + 5 : ℕ) : ℝ) + 4) * u * M
      + 4 * (((n + 1) * (q + 2) : ℕ) : ℝ) * η) - η ≤ e)
    (hρ' : |ρ' - (d + e)| ≤ u * |d + e| + η) {β : Fin q → ℝ} (hβ : ∀ l, |β l| ≤ 1) {z : Fin n → ℝ}
    (hz : ∀ j, |z j - (c j + ∑ l, G j l * β l)| ≤ ρ j) : -- --- CONCL ---
    |((∑ j, w j * z j) + b) - (c' + ∑ l, G' l * β l)| ≤ ρ' := by -- --- PROOF ---
  -- the sums as one family: the center, the radius and the generators
  let s : Option (Option (Fin q)) → SumTree (Option (Fin n))
    | none => sc | some none => sρ | some (some l) => sG l
  let v : Option (Option (Fin q)) → ℝ | none => c' | some none => d | some (some l) => G' l
  have hv : ∀ a, (s a).IsComputed u η (aux_terms w c ρ b G a) (v a)
    | none => hc | some none => hd | some (some l) => hG l
  have lsome : ((Finset.univ : Finset (Fin n)).toList.map some).length = n := by simp
  have lall : (Finset.univ : Finset (Option (Fin n))).toList.length = n + 1 := by simp
  have hlen : ∀ a, (s a).leaves.length ≤ n + 1
    | none => (hsc.length_eq.trans lall).le
    | some none => (hsρ.length_eq.trans lsome).le.trans n.le_succ
    | some (some l) => ((hsG l).length_eq.trans lsome).le.trans n.le_succ
  have hN : ∑ a, (s a).leaves.length ≤ (n + 1) * (q + 2) := by
    refine (Finset.sum_le_sum fun a _ => hlen a).trans ?_
    simp [mul_comm]
  -- their sizes are bounded by those of the values in the set
  have hm0 : ∀ j, 0 ≤ m j := fun j => le_trans
    (add_nonneg (add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)) (hρ j))
    (hm j)
  have hY : (sM.leaves.map fun i => i.elim |b| fun j => |w j| * m j).sum
      = |b| + ∑ j, |w j| * m j := aux_sum_all hsM _
  have hS : ∑ a, ((s a).leaves.map fun i => |aux_terms w c ρ b G a i|).sum
      ≤ (sM.leaves.map fun i => i.elim |b| fun j => |w j| * m j).sum := by
    rw [hY, Fintype.sum_option, Fintype.sum_option, aux_sum_all hsc, aux_sum_some hsρ,
      Finset.sum_congr rfl fun l _ => aux_sum_some (hsG l) _]
    simp only [aux_terms, Option.elim, abs_mul, abs_abs, abs_of_nonneg (hρ _)]
    rw [Finset.sum_comm, add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
    rw [← Finset.mul_sum, ← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith [hm j]) (abs_nonneg _)
  -- the computed radius is of the size of the computed sizes
  have hy : ∀ i : Option (Fin n), 0 ≤ i.elim |b| fun j => |w j| * m j
    | none => abs_nonneg _ | some j => mul_nonneg (abs_nonneg _) (hm0 j)
  have hMl : sM.leaves.length = n + 1 := hsM.length_eq.trans lall
  have hu1 : ∀ i : ℕ, i ≤ n + 1 → (i : ℝ) * u ≤ 1 / 1024 := fun i hi =>
    (mul_le_mul_of_nonneg_right (by
      have : (i : ℝ) ≤ n + 1 := by exact_mod_cast hi
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) q]) hu).trans hk
  have hn4 : n + 1 ≤ 4 * ((n + 1) * (q + 2)) := by nlinarith [Nat.zero_le (n * q)]
  have hdM := SumTree.abs_computed_le_two_mul (N := (n + 1) * (q + 2)) hu hη hd hM hy
    (hu1 _ (hlen (some none))) (hu1 _ hMl.le) ((hlen (some none)).trans hn4) (hMl.le.trans hn4)
    hM0 (sM.le_relaxed hy (by positivity) (by
      rw [hY, aux_sum_some hsρ]
      simp only [Option.elim, abs_mul, abs_abs, abs_of_nonneg (hρ _)]
      refine le_add_of_nonneg_of_le (abs_nonneg _) (Finset.sum_le_sum fun j _ => ?_)
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (hm j)) (abs_nonneg _)
      exact le_add_of_nonneg_left
        (add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _))))
  -- the raised radius pays for the rounding of all sums
  have key := SumTree.add_sum_abs_computed_sub_le hu hη hk hv
    (fun a => (hlen a).trans (by omega)) hN (Nat.mul_pos (by omega) (by omega)) hM hy
    (by omega) (hMl.le.trans hn4)
    (sM.le_relaxed hy (by positivity) hS) he hM0 hdM hρ'
  rw [Fintype.sum_option, Fintype.sum_option] at key
  have k1 : (sc.leaves.map (aux_terms w c ρ b G none)).sum = b + ∑ j, w j * c j :=
    aux_sum_all hsc _
  have k2 : (sρ.leaves.map (aux_terms w c ρ b G (some none))).sum = ∑ j, |w j| * ρ j :=
    aux_sum_some hsρ _
  have k3 : ∀ l, ((sG l).leaves.map (aux_terms w c ρ b G (some (some l)))).sum
      = ∑ j, w j * G j l := fun l => aux_sum_some (hsG l) _
  simp only [s, v, k1, k2, k3] at key
  -- the output from the exact and from the computed numbers
  have h1 := aux_point (w := w) (b := b) hz
  have h2 := aux_errors (c₁ := b + ∑ j, w j * c j) (c₂ := c') (G₁ := fun l => ∑ j, w j * G j l)
    (G₂ := G') hβ
  have h3 := abs_le.1 (le_refl |d - ∑ j, |w j| * ρ j|)
  have h4 := abs_sub_le ((∑ j, w j * z j) + b)
    ((b + ∑ j, w j * c j) + ∑ l, (∑ j, w j * G j l) * β l) (c' + ∑ l, G' l * β l)
  linarith [h3.1]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
