module

public import CORALean.Global.Float.SumTreeComputedLe
public import CORALean.Global.Float.SumTreeLeRelaxed
public import CORALean.Global.Float.SumTreeOutwardError
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# A set on rescaled factors holds the points whose factors lie in a box

A split leaves the factors `β` in a box `f ± g`. With `β = f + g β'` the set `{c + G β + p}` becomes
one on factors `β'` in `[-1, 1]` with the center `c + G f` and the generators `g G`, computed to
nearest in any order. Raised by the outward error of `|c| + Σ |G| w + ρ`, `w = |f| + g`, its radius
holds every point whose factors lie in the box, with factors `β'` that do not depend on the
coordinate.

## Inputs
* `u` – relative error of an operation
* `η` – absolute error of an operation, the least normal number
* `q` – number of generators
* `c` – center
* `ρ` – radius
* `G` – generators
* `f` – center of the factors' box
* `g` – radius of the factors' box
* `w` – computed sizes `|f| + g` of the factors
* `sc` – order of the center's sum
* `sM` – order of the sizes' sum
* `c'` – computed center
* `M` – computed sizes
* `e` – computed error
* `ρ'` – computed raised radius
* `G'` – computed generators
* `β` – factors in the box
* `β'` – the same on the new scale
* `z` – point of the set

## Hypotheses
* `hu` – the relative error is not negative
* `hη` – the absolute error is not negative
* `hk` – the set has few enough generators for the formula
* `hρ` – the radius is not negative
* `hg` – nor are those of the box
* `hw0` – the computed sizes of the factors are not negative
* `hw` – they are rounded, a sum of two numbers without underflow
* `hsc` – the center sums all products and the old center
* `hsM` – the sizes sum all products, the center and the radius
* `hc` – the center is computed
* `hG` – the generators are rounded products
* `hM` – the sizes are computed
* `he` – `e` is `2 (k + 4) u M + 4 N η` with `k = q + 4` and `N = 2 q + 2`, up to its own rounding
  and a flush to zero
* `hM0` – the computed sizes are not negative
* `hρ'` – `ρ'` is `ρ + e`, rounded
* `hβ'` – the new factors are in `[-1, 1]`
* `hβ` – they give the old ones
* `hz` – the point is within the radius of `c + G β`

## Conclusion
* the point is within the raised radius of `c' + G' β'`
-/

-- Authors:       Claude Opus 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A point of the set from the computed center and generators. -/
private theorem aux_point {q : ℕ} {c c' ρ z : ℝ} {G G' f g β β' : Fin q → ℝ}
    (hβ' : ∀ l, |β' l| ≤ 1) (hβ : ∀ l, β l = f l + g l * β' l)
    (hz : |z - (c + ∑ l, G l * β l)| ≤ ρ) : -- --- CONCL ---
    |z - (c' + ∑ l, G' l * β' l)|
      ≤ ρ + (|c' - (c + ∑ l, G l * f l)| + ∑ l, |G' l - G l * g l|) := by -- --- PROOF ---
  have h : z - (c' + ∑ l, G' l * β' l) = (z - (c + ∑ l, G l * β l))
      + (-(c' - (c + ∑ l, G l * f l)) + ∑ l, -(G' l - G l * g l) * β' l) := by
    have : ∑ l, G l * β l = ∑ l, G l * f l + ∑ l, G l * g l * β' l := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => by rw [hβ l]; ring
    rw [this]
    simp only [neg_mul, sub_mul, Finset.sum_neg_distrib, Finset.sum_sub_distrib]
    ring
  -- the factors do not raise the errors of the generators
  have h1 : |∑ l, -(G' l - G l * g l) * β' l| ≤ ∑ l, |G' l - G l * g l| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [abs_mul, abs_neg]
    exact mul_le_of_le_one_right (abs_nonneg _) (hβ' l)
  rw [h]
  refine (abs_add_le _ _).trans (add_le_add hz ((abs_add_le _ _).trans (add_le_add ?_ h1)))
  exact (abs_neg _).le


-- =======================================  MAIN THEOREM  ======================================= --

theorem outwardRescaled_holds {u η : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) {q : ℕ}
    (hk : (((q + 4 : ℕ) : ℝ) + 4) * u ≤ 1 / 1024) {c ρ : ℝ} {G f g w : Fin q → ℝ} (hρ : 0 ≤ ρ)
    (hg : ∀ l, 0 ≤ g l) (hw0 : ∀ l, 0 ≤ w l) (hw : ∀ l, |w l - (|f l| + g l)| ≤ u * (|f l| + g l))
    {sc : SumTree (Option (Fin q))} {sM : SumTree (Option (Option (Fin q)))}
    (hsc : sc.leaves.Perm Finset.univ.toList) (hsM : sM.leaves.Perm Finset.univ.toList)
    {c' M e ρ' : ℝ} {G' : Fin q → ℝ}
    (hc : sc.IsComputed u η (fun i => i.elim c fun l => G l * f l) c')
    (hG : ∀ l, |G' l - G l * g l| ≤ u * |G l * g l| + η)
    (hM : sM.IsComputed u η
      (fun i => i.elim ρ fun i => i.elim |c| fun l => |G l| * w l) M)
    (he : 1023 / 1024 * (2 * (((q + 4 : ℕ) : ℝ) + 4) * u * M + 4 * ((2 * q + 2 : ℕ) : ℝ) * η) - η
      ≤ e) (hM0 : 0 ≤ M) (hρ' : |ρ' - (ρ + e)| ≤ u * |ρ + e| + η) {β β' : Fin q → ℝ}
    (hβ' : ∀ l, |β' l| ≤ 1) (hβ : ∀ l, β l = f l + g l * β' l) {z : ℝ}
    (hz : |z - (c + ∑ l, G l * β l)| ≤ ρ) : -- --- CONCL ---
    |z - (c' + ∑ l, G' l * β' l)| ≤ ρ' := by -- --- PROOF ---
  -- the sums as one family: the center and the generators
  let x : Option (Fin q) → Option (Fin q) → ℝ
    | none => fun i => i.elim c fun l => G l * f l | some l => fun _ => G l * g l
  let s : Option (Fin q) → SumTree (Option (Fin q)) | none => sc | some _ => .leaf none
  let v : Option (Fin q) → ℝ | none => c' | some l => G' l
  have hv : ∀ i, (s i).IsComputed u η (x i) (v i) | none => hc | some l => .leaf (hG l)
  have l1 : sc.leaves.length = q + 1 := by simp [hsc.length_eq]
  have l2 : sM.leaves.length = q + 2 := by simp [hsM.length_eq]
  have hlen : ∀ i, (s i).leaves.length ≤ q + 4
    | none => by simp only [s]; omega
    | some l => by simp only [s, SumTree.leaves, List.length_singleton]; omega
  have hN : ∑ i, (s i).leaves.length ≤ 2 * q + 2 := by
    rw [Fintype.sum_option]
    simp only [s, l1, SumTree.leaves, List.length_singleton, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    omega
  -- their sizes are bounded by those of the values
  have hy : ∀ i : Option (Option (Fin q)),
      0 ≤ i.elim ρ fun i => i.elim |c| fun l => |G l| * w l
    | none => hρ
    | some none => abs_nonneg _
    | some (some l) => mul_nonneg (abs_nonneg _) (hw0 l)
  have hY : (sM.leaves.map fun i => i.elim ρ fun i => i.elim |c| fun l => |G l| * w l).sum
      = ρ + (|c| + ∑ l, |G l| * w l) := by
    rw [(hsM.map _).sum_eq, Finset.sum_map_toList, Fintype.sum_option, Fintype.sum_option]
    rfl
  have hS : ∑ i, ((s i).leaves.map fun j => |x i j|).sum
      = |c| + ∑ l, |G l| * (|f l| + g l) := by
    rw [Fintype.sum_option]
    simp only [s, x, (hsc.map _).sum_eq, Finset.sum_map_toList, Fintype.sum_option, Option.elim,
      SumTree.leaves, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, abs_mul,
      abs_of_nonneg (hg _), mul_add, Finset.sum_add_distrib, add_assoc]
  -- the computed sizes of the factors are hardly too small
  have hwl : ∑ l, |G l| * (|f l| + g l) ≤ 1025 / 1024 * ∑ l, |G l| * w l := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    have h0 : 0 ≤ |f l| + g l := add_nonneg (abs_nonneg _) (hg l)
    have h1 : u ≤ 1 / 4096 := by
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (q + 4)) hu
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 h0
    have h3 : |f l| + g l ≤ 1025 / 1024 * w l := by linarith [(abs_le.1 (hw l)).1]
    calc _ ≤ |G l| * (1025 / 1024 * w l) := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
      _ = _ := by ring
  -- the radius is of the size of the computed sizes
  have hu1 : ((q + 2 : ℕ) : ℝ) * u ≤ 1 / 1024 :=
    (mul_le_mul_of_nonneg_right (by push_cast; linarith) hu).trans hk
  have hρM : |ρ| ≤ 2 * M + 64 * ((2 * q + 2 : ℕ) : ℝ) * η := by
    have h0 : (0 : ℝ) ≤ u * |ρ| + η := by positivity
    have := SumTree.abs_computed_le_two_mul (N := 2 * q + 2) (x := fun _ : Unit => ρ)
      (s := .leaf ()) (d := ρ) hu hη (.leaf (by simpa using h0)) hM hy (by
        simp only [SumTree.leaves, List.length_singleton]
        refine (mul_le_mul_of_nonneg_right ?_ hu).trans hu1
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) q]) (by rwa [l2])
      (by simp only [SumTree.leaves, List.length_singleton]; omega) (by omega) hM0
      (sM.le_relaxed hy (by positivity) (by
        rw [hY]
        simp only [SumTree.leaves, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero, abs_of_nonneg hρ]
        exact le_add_of_nonneg_right (add_nonneg (abs_nonneg _)
          (Finset.sum_nonneg fun l _ => mul_nonneg (abs_nonneg _) (hw0 l)))))
    exact this
  -- the raised radius pays for the rounding of all sums
  have key := SumTree.add_sum_abs_computed_sub_le hu hη hk hv hlen hN (by omega) hM hy (by omega)
    (by omega) (by
      rw [hS, hY]
      have : 0 ≤ ((2 * q + 2 : ℕ) : ℝ) * η := by positivity
      linarith [abs_nonneg c]) he hM0 hρM hρ'
  rw [Fintype.sum_option] at key
  simp only [s, v, x, (hsc.map _).sum_eq, Finset.sum_map_toList, Fintype.sum_option, Option.elim,
    SumTree.leaves, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at key
  exact (aux_point hβ' hβ hz).trans key

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
