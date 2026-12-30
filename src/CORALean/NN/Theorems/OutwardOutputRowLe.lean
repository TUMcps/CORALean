module

public import CORALean.Global.Float.SumTreeErrorLinear
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# The computed bound of an output row holds

Over the set `{c + G β + p : |β| ≤ 1, |p| ≤ ρ}` the row `a y - b` is at least
`a c - Σ |a G| - |a| ρ - b`. The products are sums computed to nearest in any order, and so is the
sum of their sizes; it is computed here negated, as an upper bound of `b - a y`. Raised by the
outward error of the sizes `|a| m + |b|`, it holds at every point of the set.

## Inputs
* `u` – relative error of an operation
* `η` – absolute error of an operation, the least normal number
* `n` – number of outputs
* `q` – number of generators
* `a` – row over the outputs
* `c` – center
* `ρ` – radius
* `m` – sizes of the values in the set
* `b` – offset
* `G` – generators
* `sc` – order of the center's sum
* `sρ` – order of the radius' sum
* `sG` – orders of the generators' sums
* `sv` – order of the sum of all of them
* `sM` – order of the sizes' sum
* `c'` – computed product with the center
* `d` – computed product with the radius
* `v` – computed sum before it is raised
* `M` – computed sizes
* `e` – computed error
* `v'` – computed raised sum
* `G'` – computed products with the generators
* `β` – factors
* `y` – point of the set

## Hypotheses
* `hu` – the relative error is not negative
* `hη` – the absolute error is not negative
* `hk` – the row has few enough terms for the formula
* `hρ` – the radius is not negative
* `hm` – the sizes bound the values in the set
* `hsc` – the center's sum takes all outputs
* `hsρ` – and so does the radius'
* `hsG` – and those of the generators
* `hsv` – the last sum takes all of them and the offset
* `hsM` – the sizes sum all outputs and the offset
* `hc` – the product with the center is computed
* `hd` – the product with the radius is computed
* `hG` – the products with the generators are computed
* `hv` – their sum is computed
* `hM` – the sizes are computed
* `he` – `e` is `2 (k + 4) u M + 4 N η` with `k = n + q + 4` and `N = n (q + 2) + 2`, up to its own
  rounding and a flush to zero
* `hv'` – `v'` is `v + e`, rounded
* `hβ` – the factors are in `[-1, 1]`
* `hy` – the point is within the radius of `c + G β`

## Conclusion
* the offset less the row at the point is at most the raised sum
-/

-- Authors:       Claude Opus 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- One sum over the outputs, computed. -/
private theorem aux_sum {u η : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) {n : ℕ} (hn : (n : ℝ) * u ≤ 1 / 1024)
    {f : Fin n → ℝ} {s : SumTree (Fin n)} (hs : s.leaves.Perm Finset.univ.toList) {v : ℝ}
    (h : s.IsComputed u η f v) : -- --- CONCL ---
    |v - ∑ j, f j|
      ≤ 1024 / 1023 * (n * u) * (∑ j, |f j|) + 1024 / 1023 * (2 * n - 1) * η := by -- --- PROOF ---
  have key := SumTree.abs_computed_sub_le_linear hu hη hn h (by simp [hs.length_eq])
  rwa [(hs.map _).sum_eq, (hs.map _).sum_eq, Finset.sum_map_toList, Finset.sum_map_toList] at key

/-- A point of the set from the exact products. -/
private theorem aux_point {n q : ℕ} {a c ρ y : Fin n → ℝ} {b : ℝ} {G : Fin n → Fin q → ℝ}
    {β : Fin q → ℝ} (hβ : ∀ l, |β l| ≤ 1)
    (hy : ∀ j, |y j - (c j + ∑ l, G j l * β l)| ≤ ρ j) : -- --- CONCL ---
    b - ∑ j, a j * y j
      ≤ b + (-(∑ j, a j * c j) + ((∑ j, |a j| * ρ j)
        + ∑ l, |∑ j, a j * G j l|)) := by -- --- PROOF ---
  have h : ∑ j, a j * y j = (∑ j, a j * c j) + (∑ l, (∑ j, a j * G j l) * β l)
      + ∑ j, a j * (y j - (c j + ∑ l, G j l * β l)) := by
    have : ∑ l, (∑ j, a j * G j l) * β l = ∑ j, a j * ∑ l, G j l * β l := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [mul_assoc]
    rw [this]
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  -- the factors and the deviation at their worst
  have h1 : -(∑ l, (∑ j, a j * G j l) * β l) ≤ ∑ l, |∑ j, a j * G j l| := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun l _ => (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hβ l)
  have h2 : -(∑ j, a j * (y j - (c j + ∑ l, G j l * β l))) ≤ ∑ j, |a j| * ρ j := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ => (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hy j) (abs_nonneg _)
  rw [h]
  linarith

/-- The sizes of all products are at most those of the values in the set. -/
private theorem aux_sizes {n q : ℕ} {a c ρ m : Fin n → ℝ} {G : Fin n → Fin q → ℝ}
    (hρ : ∀ j, 0 ≤ ρ j) (hm : ∀ j, |c j| + (∑ l, |G j l|) + ρ j ≤ m j) :
    (∑ j, |a j * c j|) + (∑ j, |(|a j| * ρ j)|) + (∑ l, ∑ j, |a j * G j l|)
      ≤ ∑ j, |a j| * m j := by
  rw [Finset.sum_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [abs_mul, abs_abs, abs_of_nonneg (hρ j), ← Finset.mul_sum, ← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith [hm j]) (abs_nonneg _)

/-- The computed sum of the offset, the center, the radius and the generators. -/
private theorem aux_outer {u η : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) {q : ℕ}
    (hk : ((q : ℝ) + 3) * u ≤ 1 / 1024) {s : SumTree (Option (Option (Option (Fin q))))}
    (hs : s.leaves.Perm Finset.univ.toList) {b c d v : ℝ} {G : Fin q → ℝ}
    (hv : s.IsComputed u η
      (fun i => i.elim b fun i => i.elim c fun i => i.elim d fun l => |G l|) v) : -- --- CONCL ---
    |v - (b + (c + (d + ∑ l, |G l|)))|
      ≤ 1024 / 1023 * ((q + 3) * u) * (|b| + (|c| + (|d| + ∑ l, |G l|)))
        + 1024 / 1023 * (2 * (q + 3) - 1) * η := by -- --- PROOF ---
  have key := SumTree.abs_computed_sub_le_linear (k := q + 3) hu hη (by push_cast; exact hk) hv
    (by simp [hs.length_eq])
  rw [(hs.map _).sum_eq, (hs.map _).sum_eq, Finset.sum_map_toList, Finset.sum_map_toList] at key
  simp only [Fintype.sum_option, Option.elim, abs_abs] at key
  exact_mod_cast key

/-- The computed sizes. -/
private theorem aux_magnitude {u η : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) {n : ℕ}
    (hk : ((n : ℝ) + 1) * u ≤ 1 / 1024) {s : SumTree (Option (Fin n))}
    (hs : s.leaves.Perm Finset.univ.toList) {b M : ℝ} {w : Fin n → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hM : s.IsComputed u η (fun i => i.elim |b| fun j => w j) M) : -- --- CONCL ---
    |M - ((∑ j, w j) + |b|)| ≤ 1024 / 1023 * ((n + 1) * u) * ((∑ j, w j) + |b|)
      + 1024 / 1023 * (2 * (n + 1) - 1) * η := by -- --- PROOF ---
  have key := SumTree.abs_computed_sub_le_linear (k := n + 1) hu hη (by push_cast; exact hk) hM
    (by simp [hs.length_eq])
  rw [(hs.map _).sum_eq, (hs.map _).sum_eq, Finset.sum_map_toList, Finset.sum_map_toList] at key
  simp only [Fintype.sum_option, Option.elim, abs_abs, abs_of_nonneg (hw _)] at key
  rw [add_comm |b|] at key
  exact_mod_cast key

/-- The size of the sum of the computed products. -/
private theorem aux_abs {q : ℕ} (b c d : ℝ) (G : Fin q → ℝ) :
    |b + (-c + (d + ∑ l, |G l|))| ≤ |b| + (|c| + (|d| + ∑ l, |G l|)) := by
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  refine (abs_add_le _ _).trans (add_le_add (abs_neg _).le ?_)
  refine (abs_add_le _ _).trans (add_le_add le_rfl (abs_of_nonneg ?_).le)
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- The errors `E` of all products, whose sizes `P`, `Q` and `S` are at most `Y` together. -/
private theorem aux_products {u η n : ℝ} {q : ℕ} {b c d C R P Q Y : ℝ} {G g S : Fin q → ℝ}
    (hu : 0 ≤ u) (hn : 0 ≤ n) (hR : 0 ≤ R)
    (e1 : |c - C| ≤ 1024 / 1023 * (n * u) * P + 1024 / 1023 * (2 * n - 1) * η)
    (e2 : |d - R| ≤ 1024 / 1023 * (n * u) * Q + 1024 / 1023 * (2 * n - 1) * η)
    (e3 : ∀ l, |G l - g l| ≤ 1024 / 1023 * (n * u) * S l + 1024 / 1023 * (2 * n - 1) * η)
    (h1 : |C| ≤ P) (h2 : R ≤ Q) (h3 : ∀ l, |g l| ≤ S l) (hY : P + Q + ∑ l, S l
      ≤ Y) : -- --- CONCL ---
    ∃ E : ℝ, 0 ≤ E ∧ E ≤ 1024 / 1023 * (n * u) * Y + 1024 / 1023 * (2 * n - 1) * η * (q + 2)
      ∧ |c| + (|d| + ∑ l, |G l|) ≤ Y + E
      ∧ b + (-C + (R + ∑ l, |g l|)) ≤ b + (-c + (d + ∑ l, |G l|)) + E := by -- --- PROOF ---
  have a1 := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => e3 l
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at a1
  have a2 := mul_le_mul_of_nonneg_left hY (by positivity : 0 ≤ 1024 / 1023 * (n * u))
  -- generator by generator, in both directions
  have a3 : ∑ l, |g l| ≤ ∑ l, |G l| + ∑ l, |G l - g l| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l _ => ?_
    have := abs_sub_abs_le_abs_sub (g l) (G l)
    rw [abs_sub_comm] at this
    linarith only [this]
  have a4 : ∑ l, |G l| ≤ ∑ l, S l + ∑ l, |G l - g l| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l _ => ?_
    linarith only [abs_sub_abs_le_abs_sub (G l) (g l), h3 l]
  have b1 := abs_sub_abs_le_abs_sub c C
  have b2 := abs_sub_abs_le_abs_sub d R
  rw [abs_of_nonneg hR] at b2
  have b3 := (abs_le.1 (le_refl |c - C|)).2
  have b4 := (abs_le.1 (le_refl |d - R|)).1
  -- the sum of the errors
  refine ⟨|c - C| + |d - R| + ∑ l, |G l - g l|, by positivity, ?_, ?_, ?_⟩
  · linarith only [a1, a2, e1, e2]
  · linarith only [a4, b1, b2, h1, h2, hY]
  · linarith only [a3, b3, b4]

/-- The error of the last sum, `Y` the sizes and `E` the errors of the products. -/
private theorem aux_last {u η n q Y W Z E v : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) (hn : 1 ≤ n)
    (hq : 0 ≤ q) (hk : (n + q + 8) * u ≤ 1 / 1024) (hY0 : 0 ≤ Y) (hE0 : 0 ≤ E)
    (hZ : Z ≤ Y + E) (hW : |W| ≤ Z)
    (hv : |v - W|
      ≤ 1024 / 1023 * ((q + 3) * u) * Z + 1024 / 1023 * (2 * (q + 3) - 1) * η) : -- --- CONCL ---
    |v - W| ≤ 1.001 * ((q + 3) * u * Y) + 0.001 * E + 1024 / 1023 * (2 * (q + 3) - 1) * η

      ∧ u * |v| ≤ 1.001 * (u * Y) + 0.001 * E + 0.001 * (2 * (q + 3) - 1) * η := by -- --- PROOF ---
  have nu : u ≤ n * u := le_mul_of_one_le_left hu hn
  have q0 : 0 ≤ q * u := by positivity
  have hq1 : (q + 3) * u ≤ 1 / 1024 := by linarith
  have hu1 : u ≤ 1 / 9216 := by linarith
  have qη : 0 ≤ q * η := by positivity
  have hY : 0 ≤ Y + E := (abs_nonneg _).trans (hW.trans hZ)
  -- the relative part at the sizes and the errors
  have h1 := mul_le_mul_of_nonneg_left hZ (by positivity : 0 ≤ (q + 3) * u)
  have h2 := mul_le_mul_of_nonneg_right hq1 hE0
  have h3 : |v - W| ≤ 1.001 * ((q + 3) * u * Y) + 0.001 * E
      + 1024 / 1023 * (2 * (q + 3) - 1) * η := by
    have h4 := mul_nonneg (by positivity : 0 ≤ (q + 3) * u) hY
    have h5 := mul_le_mul_of_nonneg_right hq1 hY
    linarith
  refine ⟨h3, ?_⟩
  -- the computed sum is of the size of the exact one
  have h6 : (q + 3) * u * Y ≤ 1 / 1024 * Y := mul_le_mul_of_nonneg_right hq1 hY0
  have h7 : |v| ≤ 1.001 * Y + 1.001 * E + 1024 / 1023 * (2 * (q + 3) - 1) * η := by
    have := abs_sub_abs_le_abs_sub v W
    linarith
  have h8 := mul_le_mul_of_nonneg_left h7 hu
  have h9 := mul_le_mul_of_nonneg_right hu1 hE0
  have h10 := mul_le_mul_of_nonneg_right hu1 qη
  have h11 := mul_le_mul_of_nonneg_right hu1 hη
  have h12 : 0 ≤ u * Y := by positivity
  linarith

/-- The computed error from the exact sizes. -/
private theorem aux_error {u η n q Y M e : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) (hn : 1 ≤ n)
    (hq : 0 ≤ q) (hk : (n + q + 8) * u ≤ 1 / 1024) (hY : 0 ≤ Y)
    (hM : |M - Y| ≤ 1024 / 1023 * ((n + 1) * u) * Y + 1024 / 1023 * (2 * (n + 1) - 1) * η)
    (he : 1023 / 1024 * (2 * (n + q + 8) * u * M + 4 * (n * (q + 2) + 2) * η) - η
      ≤ e) : -- --- CONCL ---
    1.99 * ((n + q + 8) * u * Y) + 3.98 * (n * q * η) + 7.95 * (n * η) + 6.95 * η
      ≤ e := by -- --- PROOF ---
  have nη : η ≤ n * η := le_mul_of_one_le_left hη hn
  have q0 : 0 ≤ q * u := by positivity
  have h1 := mul_le_mul_of_nonneg_right (by linarith : (n + 1) * u ≤ 1 / 1024) hY
  have h2 : 1022 / 1023 * Y - 1024 / 1023 * (2 * (n + 1) - 1) * η ≤ M := by
    linarith [(abs_le.1 hM).1]
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (n + q + 8) * u)
  have h4 := mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ (2 * (n + 1) + 1) * η)
  have h5 : 0 ≤ (n + q + 8) * u * η := by positivity
  have h6 : 0 ≤ n * q * η := by positivity
  have h7 : 0 ≤ (n + q + 8) * u * Y := by positivity
  linarith

/-- The raised sum pays for all errors, `X` the exact sum. -/
private theorem aux_close {u η n q Y X W E v M e v' : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) (hn : 1 ≤ n)
    (hq : 0 ≤ q) (hk : (n + q + 8) * u ≤ 1 / 1024) (hY : 0 ≤ Y)
    (hE : E ≤ 1024 / 1023 * (n * u) * Y + 1024 / 1023 * (2 * n - 1) * η * (q + 2))
    (hX : X ≤ W + E)
    (h1 : |v - W| ≤ 1.001 * ((q + 3) * u * Y) + 0.001 * E + 1024 / 1023 * (2 * (q + 3) - 1) * η)
    (h2 : u * |v| ≤ 1.001 * (u * Y) + 0.001 * E + 0.001 * (2 * (q + 3) - 1) * η)
    (hM : |M - Y| ≤ 1024 / 1023 * ((n + 1) * u) * Y + 1024 / 1023 * (2 * (n + 1) - 1) * η)
    (he : 1023 / 1024 * (2 * (n + q + 8) * u * M + 4 * (n * (q + 2) + 2) * η) - η ≤ e)
    (hv' : |v' - (v + e)| ≤ u * |v + e| + η) : -- --- CONCL ---
    X ≤ v' := by -- --- PROOF ---
  have h3 := aux_error hu hη hn hq hk hY hM he
  have nu : u ≤ n * u := le_mul_of_one_le_left hu hn
  have q0 : 0 ≤ q * u := by positivity
  have hu1 : u ≤ 1 / 9216 := by linarith
  -- nothing here is negative
  have p1 : 0 ≤ n * u * Y := by positivity
  have p2 : 0 ≤ q * u * Y := by positivity
  have p3 : 0 ≤ u * Y := by positivity
  have p4 : 0 ≤ n * q * η := by positivity
  have p5 : 0 ≤ q * η := by positivity
  have p6 : η ≤ n * η := le_mul_of_one_le_left hη hn
  have p7 : q * η ≤ n * (q * η) := le_mul_of_one_le_left p5 hn
  have e0 : 0 ≤ e := by linarith
  have h4 : u * |v + e| ≤ u * |v| + 1 / 9216 * e := by
    have h5 := mul_le_mul_of_nonneg_left (abs_add_le v e) hu
    have h6 := mul_le_mul_of_nonneg_right hu1 e0
    rw [abs_of_nonneg e0] at h5
    linarith
  have h5 := (abs_le.1 hv').1
  have h6 := (abs_le.1 h1).1
  linarith


-- =======================================  MAIN THEOREM  ======================================= --

theorem outwardOutputRow_le {u η : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) {n q : ℕ}
    (hk : (((n + q + 4 : ℕ) : ℝ) + 4) * u ≤ 1 / 1024) {a c ρ m : Fin n → ℝ} {b : ℝ}
    {G : Fin n → Fin q → ℝ} (hρ : ∀ j, 0 ≤ ρ j) (hm : ∀ j, |c j| + (∑ l, |G j l|) + ρ j ≤ m j)
    {sc sρ : SumTree (Fin n)} {sG : Fin q → SumTree (Fin n)}
    {sv : SumTree (Option (Option (Option (Fin q))))} {sM : SumTree (Option (Fin n))}
    (hsc : sc.leaves.Perm Finset.univ.toList) (hsρ : sρ.leaves.Perm Finset.univ.toList)
    (hsG : ∀ l, (sG l).leaves.Perm Finset.univ.toList) (hsv : sv.leaves.Perm Finset.univ.toList)
    (hsM : sM.leaves.Perm Finset.univ.toList) {c' d v M e v' : ℝ} {G' : Fin q → ℝ}
    (hc : sc.IsComputed u η (fun j => a j * c j) c')
    (hd : sρ.IsComputed u η (fun j => |a j| * ρ j) d)
    (hG : ∀ l, (sG l).IsComputed u η (fun j => a j * G j l) (G' l))
    (hv : sv.IsComputed u η
      (fun i => i.elim b fun i => i.elim (-c') fun i => i.elim d fun l => |G' l|) v)
    (hM : sM.IsComputed u η (fun i => i.elim |b| fun j => |a j| * m j) M)
    (he : 1023 / 1024 * (2 * (((n + q + 4 : ℕ) : ℝ) + 4) * u * M
      + 4 * ((n * (q + 2) + 2 : ℕ) : ℝ) * η) - η ≤ e)
    (hv' : |v' - (v + e)| ≤ u * |v + e| + η) {β : Fin q → ℝ} (hβ : ∀ l, |β l| ≤ 1) {y : Fin n → ℝ}
    (hy : ∀ j, |y j - (c j + ∑ l, G j l * β l)| ≤ ρ j) : -- --- CONCL ---
    b - ∑ j, a j * y j ≤ v' := by -- --- PROOF ---
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hn1 : (1 : ℝ) ≤ n := by
    have := sc.one_le_length_leaves
    simp only [hsc.length_eq, Finset.length_toList, Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  push_cast at hk he
  have hk' : ((n : ℝ) + q + 8) * u ≤ 1 / 1024 := by linarith
  have qu : 0 ≤ (q : ℝ) * u := by positivity
  have nu : u ≤ n * u := le_mul_of_one_le_left hu hn1
  have hnu : (n : ℝ) * u ≤ 1 / 1024 := by linarith
  -- the errors of the products
  have e1 := aux_sum hu hη hnu hsc hc
  have e2 := aux_sum hu hη hnu hsρ hd
  have e3 := fun l => aux_sum hu hη hnu (hsG l) (hG l)
  have s1 : (∑ j, |a j * c j|) + (∑ j, |(|a j| * ρ j)|) + (∑ l, ∑ j, |a j * G j l|)
      ≤ ∑ j, |a j| * m j := aux_sizes hρ hm
  have hR : 0 ≤ ∑ j, |a j| * ρ j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (hρ j)
  have hm0 : ∀ j, 0 ≤ |a j| * m j := fun j => mul_nonneg (abs_nonneg _) (le_trans
    (add_nonneg (add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)) (hρ j))
    (hm j))
  have hY0 : 0 ≤ (∑ j, |a j| * m j) + |b| :=
    add_nonneg (Finset.sum_nonneg fun j _ => hm0 j) (abs_nonneg _)
  -- together, with the sizes of the products
  obtain ⟨E, hE0, hE, hZ, hX⟩ := aux_products (b := b) (hu := hu) (n := (n : ℝ)) (by linarith) hR
    e1 e2 e3 (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => le_abs_self _)
    (fun l => Finset.abs_sum_le_sum_abs _ _) s1
  have hE' := hE.trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (abs_nonneg b)) (by positivity)) _)
  -- the last sum and the sizes, computed
  have h1 := aux_outer hu hη (by linarith) hsv hv
  rw [abs_neg] at h1
  have h2 := aux_last hu hη hn1 q0 hk' hY0 hE0 (by linarith only [hZ]) (aux_abs b c' d G') h1
  have h3 := aux_magnitude hu hη (by linarith) hsM hm0 hM
  exact (aux_point hβ hy).trans
    (aux_close hu hη hn1 q0 hk' hY0 hE' hX h2.1 h2.2 h3 (le_trans (le_of_eq (by ring)) he) hv')

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
