module

public import CORALean.ContSet.Interval.Float.Theorems.AcosOuter
public import CORALean.ContSet.Interval.Float.Theorems.AsinOuter
public import CORALean.ContSet.Interval.Float.Theorems.AtanOuter
public import CORALean.ContSet.Interval.Float.Theorems.CoshOuter
public import CORALean.ContSet.Interval.Float.Theorems.PiRangeMem
public import CORALean.ContSet.Interval.Float.Theorems.SinhOuter
public import CORALean.ContSet.Interval.Float.Theorems.TanhOuter
public import CORALean.ContSet.Taylm.Float.Definitions.Basic
public import CORALean.ContSet.Taylm.Float.Operations.TaylorCoefRange
public import CORALean.ContSet.Taylm.Float.Theorems.TimesZeroInfMem
public import CORALean.ContSet.Taylm.TaylorFunctionReal
public import CORALean.Global.ElementaryDerivBounds
public import CORALean.Global.Float.LogDownPosLe
public import CORALean.Global.Float.SqrtDownCoraLe

@[expose] public section

/-!
# `Taylm.taylorCoefRange` holds the Taylor coefficients

Where `Taylm.taylorCoefRange` returns a list, the function is smooth at every `x` of the interval
and the entry `j` holds `f⁽ʲ⁾(x) / j!`. The closed forms are the derivatives of `sin`, `cos`,
`exp`, `sinh`, `cosh`, `log`, `1 / x`, `√x` and `atan`; a range of `sin` or `cos` needs its peaks
alone, because the largest value inside is `1` or at an end. The recurrences of `tan`, `tanh`,
`asin` and `acos` are Leibniz' rule for `g' = 1 ± g²`, `w w = 1 - x²` and `w b = 1`.

## Inputs
* `p` – first tuning parameter
* `k` – second tuning parameter
* `N` – highest order
* `f` – function
* `X` – interval of `x`
* `x` – point

## Hypotheses
* `hx` – `x` lies in `X`

## Conclusion
* `f` is smooth at `x`, and every entry of a list returned holds its coefficient
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

section
open _root_.Real

private theorem Taylm.aux_iteratedDeriv_eq_of_hasDerivAt {U : Set ℝ} (hU : IsOpen U) {G : ℕ → ℝ → ℝ}
    (h : ∀ j, ∀ x ∈ U, HasDerivAt (G j) (G (j + 1) x) x) (j : ℕ) {x : ℝ}
    (hx : x ∈ U) : -- --- CONCL ---
    iteratedDeriv j (G 0) x = G j x := by -- --- PROOF ---
  induction j generalizing x with
  | zero => rw [iteratedDeriv_zero]
  | succ j ih =>
    rw [iteratedDeriv_succ]
    have e : iteratedDeriv j (G 0) =ᶠ[nhds x] G j :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => ih hy
    rw [e.deriv_eq, (h j x hx).deriv]

/-- No maximum inside. -/
private theorem Taylm.aux_sin_le_max {A B y : ℝ} (h1 : A ≤ y) (h2 : y ≤ B)
    (hn : ∀ m : ℤ, ¬ (A ≤ π / 2 + m * (2 * π) ∧ π / 2 + m * (2 * π) ≤ B)) : -- --- CONCL ---
    sin y ≤ max (sin A) (sin B) := by -- --- PROOF ---
  by_contra hlt
  push Not at hlt
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn (s := Set.Icc A B) ⟨y, h1, h2⟩
    continuous_sin.continuousOn
  have hzy : sin y ≤ sin z := hmax ⟨h1, h2⟩
  have hA : A < z := lt_of_le_of_ne hz.1 fun e => by
    rw [← e] at hzy; exact absurd (hlt.trans_le hzy) (not_lt.mpr (le_max_left _ _))
  have hB : z < B := lt_of_le_of_ne hz.2 fun e => by
    rw [e] at hzy; exact absurd (hlt.trans_le hzy) (not_lt.mpr (le_max_right _ _))
  -- the largest value is inside, so the cosine vanishes there
  have hc : cos z = 0 := by
    have := (hmax.isLocalMax (Icc_mem_nhds hA hB)).hasDerivAt_eq_zero (hasDerivAt_sin z)
    exact this
  have hs : sin z = 1 ∨ sin z = -1 := by
    have := sin_sq_add_cos_sq z
    rw [hc] at this
    exact sq_eq_one_iff.mp (by linarith)
  rcases hs with hs | hs
  · obtain ⟨m, hm⟩ := sin_eq_one_iff.mp hs
    exact hn m ⟨by rw [hm]; exact hz.1, by rw [hm]; exact hz.2⟩
  · linarith [neg_one_le_sin A, le_max_left (sin A) (sin B)]

private theorem Taylm.aux_min_le_sin {A B y : ℝ} (h1 : A ≤ y) (h2 : y ≤ B)
    (hn : ∀ m : ℤ, ¬ (A ≤ -(π / 2) + m * (2 * π) ∧ -(π / 2) + m * (2 * π) ≤ B)) :
    min (sin A) (sin B) ≤ sin y := by
  have := Taylm.aux_sin_le_max (neg_le_neg h2) (neg_le_neg h1) fun m hm => by
    refine hn (-m) ⟨?_, ?_⟩ <;> push_cast <;> linarith [hm.1, hm.2]
  rw [sin_neg, sin_neg, sin_neg, max_neg_neg, neg_le_neg_iff, min_comm] at this
  exact this

private theorem Taylm.aux_iteratedDeriv_exp (j : ℕ) (x : ℝ) : iteratedDeriv j exp x = exp x := by
  rw [iteratedDeriv_eq_iterate, iter_deriv_exp]

private theorem Taylm.aux_iteratedDeriv_sinh_cosh (j : ℕ) (x : ℝ) : -- --- CONCL ---
    iteratedDeriv j sinh x = (if j % 2 = 0 then sinh x else cosh x)
      ∧ iteratedDeriv j cosh x = if j % 2 = 0 then cosh x else sinh x := by -- --- PROOF ---
  constructor
  · refine Taylm.aux_iteratedDeriv_eq_of_hasDerivAt (U := Set.univ) isOpen_univ
      (G := fun j x => if j % 2 = 0 then sinh x else cosh x) (fun j x _ => ?_) j (Set.mem_univ x)
    rcases Nat.mod_two_eq_zero_or_one j with h | h
    · simpa [h, Nat.add_mod] using hasDerivAt_sinh x
    · simpa [h, Nat.add_mod] using hasDerivAt_cosh x
  · refine Taylm.aux_iteratedDeriv_eq_of_hasDerivAt (U := Set.univ) isOpen_univ
      (G := fun j x => if j % 2 = 0 then cosh x else sinh x) (fun j x _ => ?_) j (Set.mem_univ x)
    rcases Nat.mod_two_eq_zero_or_one j with h | h
    · simpa [h, Nat.add_mod] using hasDerivAt_cosh x
    · simpa [h, Nat.add_mod] using hasDerivAt_sinh x

/-- The factor of the derivatives of `1/x`. -/
private noncomputable def Taylm.aux_invConst : ℕ → ℝ
  | 0 => 1
  | j + 1 => Taylm.aux_invConst j * (-1 - j)

private theorem Taylm.aux_hasDerivAt_invPow (j : ℕ) {x : ℝ} (hx : x ≠ 0) (C : ℝ) : -- --- CONCL ---
    HasDerivAt (fun x => 1 / x ^ (j + 1) * C) (1 / x ^ (j
      + 2) * (C * (-1 - j))) x := by -- --- PROOF ---
  have h := (((hasDerivAt_pow (j + 1) x).inv (pow_ne_zero _ hx))).mul_const C
  have e : (fun x : ℝ => 1 / x ^ (j + 1) * C) = fun y => (fun x => x ^ (j + 1))⁻¹ y * C := by
    funext y; simp [one_div]
  rw [e]
  refine h.congr_deriv ?_
  push_cast
  field_simp
  ring

private theorem Taylm.aux_iteratedDeriv_inv_eq (j : ℕ) {x : ℝ} (hx : x ≠ 0) :
    iteratedDeriv j (fun x : ℝ => x⁻¹) x = 1 / x ^ (j + 1) * Taylm.aux_invConst j := by
  have := Taylm.aux_iteratedDeriv_eq_of_hasDerivAt (U := {0}ᶜ) isOpen_compl_singleton
    (G := fun j x => 1 / x ^ (j + 1) * Taylm.aux_invConst j)
        (fun j x hx => Taylm.aux_hasDerivAt_invPow j hx _) j hx
  simpa [Taylm.aux_invConst] using this

private theorem Taylm.aux_iteratedDeriv_log_eq (j : ℕ) {x : ℝ} (hx : 0 < x) : -- --- CONCL ---
    iteratedDeriv (j + 1) log x = 1 / x ^ (j + 1) * Taylm.aux_invConst j := by -- --- PROOF ---
  have := Taylm.aux_iteratedDeriv_eq_of_hasDerivAt (U := Set.Ioi 0) isOpen_Ioi
    (G := fun j x => match j with
      | 0 => log x
      | j + 1 => 1 / x ^ (j + 1) * Taylm.aux_invConst j) (fun j x hx => ?_) (j + 1) hx
  · exact this
  · cases j with
    | zero => simpa [Taylm.aux_invConst] using hasDerivAt_log (ne_of_gt hx)
    | succ j => exact Taylm.aux_hasDerivAt_invPow j (ne_of_gt hx) _

private noncomputable def Taylm.aux_sqrtConst : ℕ → ℝ
  | 0 => 1
  | j + 1 => Taylm.aux_sqrtConst j * (1 / 2 - j)

private theorem Taylm.aux_iteratedDeriv_sqrt_eq (j : ℕ) {x : ℝ} (hx : 0 < x) : -- --- CONCL ---
    iteratedDeriv j sqrt x = sqrt x / x ^ j * Taylm.aux_sqrtConst j := by -- --- PROOF ---
  have := Taylm.aux_iteratedDeriv_eq_of_hasDerivAt (U := Set.Ioi 0) isOpen_Ioi
    (G := fun j x => sqrt x / x ^ j * Taylm.aux_sqrtConst j) (fun j x hx => ?_) j hx
  · simpa [Taylm.aux_sqrtConst] using this
  · have hx : 0 < x := hx
    have hs : 0 < sqrt x := sqrt_pos.mpr hx
    have h := ((hasDerivAt_sqrt hx.ne').div (hasDerivAt_pow j x) (pow_ne_zero _ hx.ne')).mul_const
      (Taylm.aux_sqrtConst j)
    refine h.congr_deriv ?_
    have e : sqrt x * sqrt x = x := mul_self_sqrt hx.le
    rw [Taylm.aux_sqrtConst]
    -- the derivative of the quotient is the next one
    cases j with
    | zero =>
      have e' : sqrt x ^ 2 = x := sq_sqrt hx.le
      field_simp
      rw [e']
      push_cast
      ring
    | succ j =>
      push_cast
      field_simp
      have e' : sqrt x ^ 2 = x := sq_sqrt hx.le
      rw [e']
      ring

private theorem Taylm.aux_iteratedDeriv_arctan_eq (j : ℕ) (x : ℝ) : -- --- CONCL ---
    iteratedDeriv (j + 1) arctan x = (j.factorial : ℝ)
      * (cos (arctan x) ^ (j + 1) * sin ((j + 1) * (arctan x + π / 2))) := by -- --- PROOF ---
  refine Taylm.aux_iteratedDeriv_eq_of_hasDerivAt (U := Set.univ) isOpen_univ
    (G := fun j x => match j with
      | 0 => arctan x
      | j + 1 => (j.factorial : ℝ)
        * (cos (arctan x) ^ (j + 1) * sin ((j + 1) * (arctan x + π / 2))))
    (fun j x _ => ?_) (j + 1) (Set.mem_univ x)
  have hat := hasDerivAt_arctan x
  have hsq : 1 / (1 + x ^ 2) = cos (arctan x) ^ 2 := by rw [cos_sq_arctan]
  rw [hsq] at hat
  -- the angle turns by a quarter with every derivative
  cases j with
  | zero =>
    refine hat.congr_deriv ?_
    simp [sin_add_pi_div_two]; ring
  | succ j =>
    have h := (((hat.cos).pow (j + 1)).mul (((hat.add_const (π / 2)).const_mul
        ((j : ℝ) + 1)).sin)).const_mul
      (j.factorial : ℝ)
    refine h.congr_deriv ?_
    set t := arctan x
    have e : sin ((((j + 1 : ℕ) : ℝ) + 1) * (t + π / 2))
        = cos (((j : ℝ) + 1) * (t + π / 2)) * cos t - sin (((j : ℝ) + 1) * (t + π / 2)) *
            sin t := by
      rw [← cos_add, ← sin_add_pi_div_two]; congr 1; push_cast; ring
    simp only [Pi.pow_apply]
    rw [e, Nat.factorial_succ]
    push_cast [Nat.add_sub_cancel]
    ring

end


private theorem Taylm.aux_sqrt_div_pow_anti {a b : ℝ} (ha : 0 < a) (h : a ≤ b)
    (j : ℕ) : -- --- CONCL ---
    Real.sqrt b / b ^ (j + 1) ≤ Real.sqrt a / a ^ (j + 1) := by -- --- PROOF ---
  have hb := ha.trans_le h
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have e1 := Real.mul_self_sqrt ha.le
  have e2 := Real.mul_self_sqrt hb.le
  have s := Real.sqrt_le_sqrt h
  have sa := Real.sqrt_nonneg a
  have sb := Real.sqrt_nonneg b
  have h1 : Real.sqrt b * a ≤ Real.sqrt a * b := by
    calc Real.sqrt b * a = Real.sqrt a * (Real.sqrt a * Real.sqrt b) := by
          nth_rewrite 1 [← e1]; ring
      _ ≤ Real.sqrt a * (Real.sqrt b * Real.sqrt b) := by gcongr
      _ = _ := by rw [e2]
  calc Real.sqrt b * a ^ (j + 1) = (Real.sqrt b * a) * a ^ j := by ring
    _ ≤ (Real.sqrt a * b) * b ^ j := by gcongr
    _ = _ := by ring

/-- Shifted into the first arch. -/
private theorem Taylm.aux_exists_tan_arch {l u : ℝ} (hlu : l ≤ u) (hw : u - l < Real.pi)
    (hc : 0 < Real.cos l ∧ 0 < Real.cos u ∨ Real.cos l < 0 ∧ Real.cos u < 0) : -- --- CONCL ---
    ∃ k : ℤ, -(Real.pi / 2) < l - k * Real.pi ∧ u - k * Real.pi < Real.pi / 2 := by -- --- PROOF ---
  have key : ∀ l u : ℝ, l ≤ u → u - l < Real.pi → 0 < Real.cos l → 0 < Real.cos u →
      ∃ k : ℤ, -(Real.pi / 2) < l - k * Real.pi ∧ u - k * Real.pi < Real.pi / 2 := by
    intro l u hlu hw hl hu
    have hπ := Real.pi_pos
    -- the number of whole turns below `l`
    set m := ⌊(l + Real.pi / 2) / (2 * Real.pi)⌋
    have m1 := Int.floor_le ((l + Real.pi / 2) / (2 * Real.pi))
    have m2 := Int.lt_floor_add_one ((l + Real.pi / 2) / (2 * Real.pi))
    rw [le_div_iff₀ (by positivity)] at m1
    rw [div_lt_iff₀ (by positivity)] at m2
    change (m : ℝ) * _ ≤ _ at m1
    change _ < ((m : ℝ) + 1) * _ at m2
    have el : Real.cos (l - m * (2 * Real.pi)) = Real.cos l := Real.cos_sub_int_mul_two_pi l m
    have eu : Real.cos (u - m * (2 * Real.pi)) = Real.cos u := Real.cos_sub_int_mul_two_pi u m
    -- both ends lie in the arch around `0`
    have l2 : l - m * (2 * Real.pi) < Real.pi / 2 := by
      by_contra h
      have := Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.mp h) (by linarith)
      linarith
    have l1 : -(Real.pi / 2) < l - m * (2 * Real.pi) := by
      refine lt_of_le_of_ne (by linarith) fun h => ?_
      rw [← h, Real.cos_neg, Real.cos_pi_div_two] at el
      linarith
    have u2 : u - m * (2 * Real.pi) < Real.pi / 2 := by
      by_contra h
      have := Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.mp h) (by linarith)
      linarith
    exact ⟨2 * m, by push_cast; linarith, by push_cast; linarith⟩
  rcases hc with hc | hc
  · exact key l u hlu hw hc.1 hc.2
  · obtain ⟨k, h1, h2⟩ := key (l + Real.pi) (u + Real.pi) (by linarith) (by linarith)
      (by rw [Real.cos_add_pi]; linarith) (by rw [Real.cos_add_pi]; linarith)
    exact ⟨k - 1, by push_cast; linarith, by push_cast; linarith⟩

private theorem Taylm.aux_tan_mono_arch {l u x : ℝ} {k : ℤ} (h1 : -(Real.pi / 2) < l - k * Real.pi)
    (h2 : u - k * Real.pi < Real.pi / 2) (hl : l ≤ x) (hu : x ≤ u) : -- --- CONCL ---
    Real.tan l ≤ Real.tan x ∧ Real.tan x ≤ Real.tan u ∧ Real.cos x ≠ 0 := by -- --- PROOF ---
  rw [← Real.tan_sub_int_mul_pi l k, ← Real.tan_sub_int_mul_pi x k, ← Real.tan_sub_int_mul_pi u k]
  have hm := Real.strictMonoOn_tan.monotoneOn
  refine ⟨hm ⟨h1, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith),
    hm ⟨by linarith, by linarith⟩ ⟨by linarith, h2⟩ (by linarith), fun h => ?_⟩
  have := Real.cos_pos_of_mem_Ioo (x := x - k * Real.pi) ⟨by linarith, by linarith⟩
  rw [Real.cos_sub_int_mul_pi, h, mul_zero] at this
  exact lt_irrefl _ this

/-- The symmetric sum in pairs. -/
private theorem Taylm.aux_sum_mul_reflect (A : ℕ → ℝ) (m : ℕ) : -- --- CONCL ---
    ∑ i ∈ Finset.range (m + 1), A i * A (m - i) = (if m % 2 = 0 then A (m / 2) * A (m / 2) else 0)
      + ∑ i ∈ Finset.range ((m + 1) / 2), A i * A (m - i) * 2 := by -- --- PROOF ---
  rcases Nat.even_or_odd' m with ⟨h, rfl | rfl⟩
  · have e : (2 * h + 1) / 2 = h := by omega
    rw [e, if_pos (by omega), Nat.mul_div_cancel_left h two_pos,
      show 2 * h + 1 = (h + 1) + h by omega, Finset.sum_range_add, Finset.sum_range_succ,
      ← Finset.sum_range_reflect (fun x => A (h + 1 + x) * A (2 * h - (h + 1 + x))),
      show 2 * h - h = h by omega]
    have : ∑ j ∈ Finset.range h, A (h + 1 + (h - 1 - j)) * A (2 * h - (h + 1 + (h - 1 - j)))
        = ∑ i ∈ Finset.range h, A i * A (2 * h - i) :=
      Finset.sum_congr rfl fun j hj => by
        have := Finset.mem_range.mp hj
        rw [show h + 1 + (h - 1 - j) = 2 * h - j by omega,
          show 2 * h - (2 * h - j) = j by omega, mul_comm]
    rw [this, ← Finset.sum_mul]
    ring
  -- an odd `m` has no middle term
  · have e : (2 * h + 1 + 1) / 2 = h + 1 := by omega
    rw [e, if_neg (by omega), show 2 * h + 1 + 1 = (h + 1) + (h + 1) by omega,
      Finset.sum_range_add,
      ← Finset.sum_range_reflect (fun x => A (h + 1 + x) * A (2 * h + 1 - (h + 1 + x)))]
    have : ∑ j ∈ Finset.range (h + 1), A (h + 1 + (h + 1 - 1 - j))
          * A (2 * h + 1 - (h + 1 + (h + 1 - 1 - j)))
        = ∑ i ∈ Finset.range (h + 1), A i * A (2 * h + 1 - i) :=
      Finset.sum_congr rfl fun j hj => by
        have := Finset.mem_range.mp hj
        rw [show h + 1 + (h + 1 - 1 - j) = 2 * h + 1 - j by omega,
          show 2 * h + 1 - (2 * h + 1 - j) = j by omega, mul_comm]
    rw [this, ← Finset.sum_mul]
    ring

/-- Leibniz, in Taylor coefficients. -/
private theorem Taylm.aux_taylorCoeff_mul {f g : ℝ → ℝ} {x : ℝ} (m : ℕ) (hf : ContDiffAt ℝ m f x)
    (hg : ContDiffAt ℝ m g x) : -- --- CONCL ---
    iteratedDeriv m (f * g) x / (m.factorial : ℝ) = ∑ i ∈ Finset.range (m + 1),
      iteratedDeriv i f x / (i.factorial : ℝ)
        * (iteratedDeriv (m - i) g x / ((m - i).factorial : ℝ)) := by -- --- PROOF ---
  rw [iteratedDeriv_mul hf hg, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ m := by have := Finset.mem_range.mp hi; omega
  have := Nat.choose_mul_factorial_mul_factorial hi
  have e : (m.factorial : ℝ) = (m.choose i : ℝ) * i.factorial * (m - i).factorial := by
    exact_mod_cast this.symm
  have h1 : (m.choose i : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi).ne'
  have h2 : (i.factorial : ℝ) ≠ 0 := by positivity
  have h3 : ((m - i).factorial : ℝ) ≠ 0 := by positivity
  rw [e]
  field_simp

/-- The recurrence of a solution of `g' = 1 + σ g²`. -/
private theorem Taylm.aux_taylorCoeff_riccati {g : ℝ → ℝ} {σ x : ℝ} (hg : ∀ m : ℕ, ContDiffAt ℝ m
    g x)
    (h : ∀ᶠ y in nhds x, HasDerivAt g (1 + σ * g y ^ 2) y) (m : ℕ) : -- --- CONCL ---
    iteratedDeriv (m + 1) g x / ((m + 1).factorial : ℝ)
      = ((∑ i ∈ Finset.range (m + 1), iteratedDeriv i g x / (i.factorial : ℝ)
        * (iteratedDeriv (m - i) g x / ((m - i).factorial : ℝ))) * σ
          + (if m = 0 then 1 else 0)) * (1 / ((m + 1 : ℕ) : ℝ)) := by -- --- PROOF ---
  have e : deriv g =ᶠ[nhds x] ((fun _ => (1 : ℝ)) + fun y => σ * (g * g) y) := by
    filter_upwards [h] with y hy
    rw [hy.deriv]; simp [sq]
  have hc : ContDiffAt ℝ m (fun y => σ * (g * g) y) x := contDiffAt_const.mul ((hg m).mul (hg m))
  rw [iteratedDeriv_succ', e.iteratedDeriv_eq, iteratedDeriv_add contDiffAt_const hc,
    iteratedDeriv_const, iteratedDeriv_const_mul_field, ← Taylm.aux_taylorCoeff_mul m (hg m) (hg m),
    Nat.factorial_succ]
  have hm : (m.factorial : ℝ) ≠ 0 := by positivity
  push_cast
  split_ifs with h0
  · subst h0; simp; ring
  · field_simp
    ring


/-- The series of `1 - y²`. -/
private theorem Taylm.aux_taylorCoeff_one_sub_sq (m : ℕ) (x : ℝ) : -- --- CONCL ---
    iteratedDeriv m (fun y : ℝ => 1 - y ^ 2) x / (m.factorial : ℝ)
      = if m = 0 then 1 - x ^ 2 else if m = 1 then x * (-2) else if m
        = 2 then -1 else 0 := by -- --- PROOF ---
  have := Taylm.aux_iteratedDeriv_eq_of_hasDerivAt (U := Set.univ) isOpen_univ
    (G := fun j x => match j with
      | 0 => 1 - x ^ 2
      | 1 => x * (-2)
      | 2 => -2
      | _ + 3 => 0) (fun j x _ => ?_) m (Set.mem_univ x)
  -- over the factorials
  · refine (congrArg (· / (m.factorial : ℝ)) this).trans ?_
    match m with
    | 0 => simp
    | 1 => simp
    | 2 => norm_num [Nat.factorial]
    | m + 3 => simp
  · match j with
    -- the derivatives in turn
    | 0 => exact (((hasDerivAt_id x).pow 2).const_sub 1).congr_deriv (by simp; ring)
    | 1 => exact ((hasDerivAt_id x).mul_const (-2)).congr_deriv (by simp)
    | 2 => exact hasDerivAt_const x _
    | m + 3 => exact hasDerivAt_const x _

section
variable {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1)
include hx

private theorem Taylm.aux_one_sub_sq_pos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]

private theorem Taylm.aux_contDiffAt_root (m : ℕ) : ContDiffAt ℝ m (fun y : ℝ => Real.sqrt
    (1 - y ^ 2)) x :=
  (contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt (Taylm.aux_one_sub_sq_pos hx).ne'

private theorem Taylm.aux_contDiffAt_root_inv (m : ℕ) :
    ContDiffAt ℝ m (fun y : ℝ => (Real.sqrt (1 - y ^ 2))⁻¹) x :=
  (Taylm.aux_contDiffAt_root hx m).inv (Real.sqrt_pos.mpr (Taylm.aux_one_sub_sq_pos hx)).ne'

/-- The coefficients of `w = √(1 - x²)`. -/
private theorem Taylm.aux_taylorCoeff_root (m : ℕ) (hm : 1 ≤ m) : -- --- CONCL ---
    let W := fun j => iteratedDeriv j (fun y : ℝ => Real.sqrt (1 - y ^ 2)) x / (j.factorial : ℝ)
    W m = ((if m = 0 then 1 - x ^ 2 else if m = 1 then x * (-2) else if m = 2 then -1 else 0)
      - ∑ i ∈ Finset.range (m - 1), W (i + 1) * W (m - (i + 1))) / (W 0 * 2) := by -- --- PROOF ---
  intro W
  have h := Taylm.aux_taylorCoeff_mul m (Taylm.aux_contDiffAt_root hx m)
      (Taylm.aux_contDiffAt_root hx m)
  have e : (fun y : ℝ => Real.sqrt (1 - y ^ 2)) * (fun y : ℝ => Real.sqrt (1 - y ^ 2))
      =ᶠ[nhds x] fun y => 1 - y ^ 2 := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact Real.mul_self_sqrt (Taylm.aux_one_sub_sq_pos hy).le
  rw [e.iteratedDeriv_eq, Taylm.aux_taylorCoeff_one_sub_sq] at h
  obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
  change _ = ∑ j ∈ Finset.range (i + 1 + 1), W j * W (i + 1 - j) at h
  rw [Finset.sum_range_succ, Finset.sum_range_succ', Nat.sub_self] at h
  have h0 : 0 < W 0 := by
    simpa [W] using Real.sqrt_pos.mpr (Taylm.aux_one_sub_sq_pos hx)
  rw [eq_div_iff (by positivity), h]
  simp only [Nat.add_sub_cancel, Nat.sub_zero]
  ring

/-- The coefficients of `1 / w`. -/
private theorem Taylm.aux_taylorCoeff_root_inv (m : ℕ) (hm : 1 ≤ m) : -- --- CONCL ---
    let W := fun j => iteratedDeriv j (fun y : ℝ => Real.sqrt (1 - y ^ 2)) x / (j.factorial : ℝ)
    let B := fun j => iteratedDeriv j (fun y : ℝ => (Real.sqrt (1 - y ^ 2))⁻¹) x
      / (j.factorial : ℝ)
    B m = -(∑ i ∈ Finset.range m, W (i + 1) * B (m - (i + 1))) / W 0 := by -- --- PROOF ---
  intro W B
  have h := Taylm.aux_taylorCoeff_mul m (Taylm.aux_contDiffAt_root hx m)
      (Taylm.aux_contDiffAt_root_inv hx m)
  have e : (fun y : ℝ => Real.sqrt (1 - y ^ 2)) * (fun y : ℝ => (Real.sqrt (1 - y ^ 2))⁻¹)
      =ᶠ[nhds x] fun _ => 1 := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (Taylm.aux_one_sub_sq_pos hy)).ne'
  rw [e.iteratedDeriv_eq, iteratedDeriv_const, if_neg (by omega), zero_div] at h
  change _ = ∑ j ∈ Finset.range (m + 1), W j * B (m - j) at h
  rw [Finset.sum_range_succ'] at h
  have h0 : 0 < W 0 := by
    simpa [W] using Real.sqrt_pos.mpr (Taylm.aux_one_sub_sq_pos hx)
  rw [eq_div_iff h0.ne']
  simp only [Nat.sub_zero] at h
  linarith

omit hx in
/-- The coefficients of `asin`. -/
private theorem Taylm.aux_taylorCoeff_arcsin (m : ℕ) : -- --- CONCL ---
    iteratedDeriv (m + 1) Real.arcsin x / ((m + 1).factorial : ℝ)
      = iteratedDeriv m (fun y : ℝ => (Real.sqrt (1 - y ^ 2))⁻¹) x / (m.factorial : ℝ)
        * (1 / ((m + 1 : ℕ) : ℝ)) := by -- --- PROOF ---
  -- the derivative of `asin` is `1 / √(1 - y²)`
  rw [iteratedDeriv_succ', Real.deriv_arcsin, Nat.factorial_succ]
  simp only [one_div]
  have : (m.factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

omit hx in
private theorem Taylm.aux_iteratedDeriv_arccos_succ (m : ℕ) : -- --- CONCL ---
    iteratedDeriv (m + 1) Real.arccos x
      = -iteratedDeriv (m + 1) Real.arcsin x := by -- --- PROOF ---
  rw [iteratedDeriv_succ', iteratedDeriv_succ', ← iteratedDeriv_neg]
  -- the derivatives of the two differ by the sign
  congr 1
  funext y
  simp [Real.deriv_arccos, Real.deriv_arcsin]
end


variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]

private theorem Taylm.aux_inRange_const (c : 𝕋) : Taylm.IsInRange ⟨c, c⟩ (toReal c) :=
  ⟨le_rfl, le_rfl⟩

private theorem Taylm.aux_inRange_one : Taylm.IsInRange (⟨one, one⟩ : Interval 𝕋) 1 := by
  simp [Taylm.IsInRange, toReal_one]
private theorem Taylm.aux_inRange_zero : Taylm.IsInRange (⟨zero, zero⟩ : Interval 𝕋) 0 := by
  simp [Taylm.IsInRange, toReal_zero]

private theorem Taylm.aux_inRange_timesZeroInf {a b : Interval 𝕋} {x y : ℝ} (hx : Taylm.IsInRange
    a x)
    (hy : Taylm.IsInRange b y) : Taylm.IsInRange (Taylm.timesZeroInf a b) (x * y) :=
  Taylm.timesZeroInf_mem hx.1 hx.2 hy.1 hy.2

private theorem Taylm.aux_inRange_mul {a b : Interval 𝕋} {x y : ℝ} (hx : Taylm.IsInRange a x)
    (hy : Taylm.IsInRange b y) : -- --- CONCL ---
    Taylm.IsInRange (Taylm.step_rangeMul a b) (x * y) := by -- --- PROOF ---
  -- the product lies between the corners
  have hc := Real.Interval.mul_between_corners hx.1 hx.2 hy.1 hy.2
  simp only [Real.Interval.mulLo, Real.Interval.mulHi] at hc
  simp only [Taylm.IsInRange, Taylm.step_rangeMul, toReal_minimum, toReal_maximum]
  exact ⟨le_trans (min_le_min (min_le_min (mulDown_le_mul _ _) (mulDown_le_mul _ _))
      (min_le_min (mulDown_le_mul _ _) (mulDown_le_mul _ _))) hc.1,
    hc.2.trans (max_le_max (max_le_max (mul_le_mulUp _ _) (mul_le_mulUp _ _))
      (max_le_max (mul_le_mulUp _ _) (mul_le_mulUp _ _)))⟩

private theorem Taylm.aux_inRange_plus {a b : Interval 𝕋} {x y : ℝ} (hx : Taylm.IsInRange a x)
    (hy : Taylm.IsInRange b y) : Taylm.IsInRange (Taylm.step_coefPlus a b) (x + y) :=
  -- every end by its rounding
  ⟨(addDown_le_add _ _).trans (add_le_add hx.1 hy.1),
    (add_le_add hx.2 hy.2).trans (add_le_addUp _ _)⟩

private theorem Taylm.aux_inRange_minus {a b : Interval 𝕋} {x y : ℝ} (hx : Taylm.IsInRange a x)
    (hy : Taylm.IsInRange b y) :
    Taylm.IsInRange ⟨subDown a.inf b.sup, subUp a.sup b.inf⟩ (x - y) :=
  ⟨(subDown_le_sub _ _).trans (sub_le_sub hx.1 hy.2),
    (sub_le_sub hx.2 hy.1).trans (sub_le_subUp _ _)⟩

private theorem Taylm.aux_inRange_neg {a : Interval 𝕋} {x : ℝ} (hx : Taylm.IsInRange a x) :
    Taylm.IsInRange ⟨neg a.sup, neg a.inf⟩ (-x) := by
  simp only [Taylm.IsInRange, toReal_neg]
  exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

private theorem Taylm.aux_inRange_int (j : ℤ) : Taylm.IsInRange (Taylm.step_int j : Interval 𝕋) j :=
  intDown_le_intUp j

private theorem Taylm.aux_inRange_two : Taylm.IsInRange (⟨addDown one one, addUp one one⟩ : Interval
    𝕋) 2 := by
  have h1 := addDown_le_add (one : 𝕋) one
  have h2 := add_le_addUp (one : 𝕋) one
  rw [toReal_one] at h1 h2
  constructor <;> dsimp only <;> linarith

private theorem Taylm.aux_inRange_recip {I : Interval 𝕋} {x : ℝ} (hx : Taylm.IsInRange I x)
    (h1 : 1 ≤ x) : -- --- CONCL ---
    Taylm.IsInRange (Taylm.step_recip I) (1 / x) := by -- --- PROOF ---
  have h0 : 0 < x := by linarith
  unfold Taylm.step_recip
  split_ifs with h
  · have hi := toReal_lt_of_ltStrict h
    rw [toReal_zero] at hi
    have hs : 0 < toReal I.sup := h0.trans_le hx.2
    refine ⟨(divDown_le_div _ _ hs).trans ?_, le_trans ?_ (div_le_divUp _ _ hi)⟩ <;>
      rw [toReal_one]
    · exact one_div_le_one_div_of_le h0 hx.2
    · exact one_div_le_one_div_of_le hi hx.1
  · simp only [Taylm.IsInRange, toReal_zero, toReal_one]
    exact ⟨by positivity, by rw [div_le_one h0]; exact h1⟩

private theorem Taylm.aux_inRange_factorial (j : ℕ) : -- --- CONCL ---
    Taylm.IsInRange (Taylm.step_factorial j : Interval 𝕋) (j.factorial : ℝ) := by -- --- PROOF ---
  induction j with
  | zero => simpa [Taylm.step_factorial] using Taylm.aux_inRange_one (𝕋 := 𝕋)
  | succ j ih =>
    have := Taylm.aux_inRange_mul ih (Taylm.aux_inRange_int (𝕋 := 𝕋) (j + 1 : ℕ))
    rw [Nat.factorial_succ, mul_comm, Nat.cast_mul]
    simpa [Taylm.step_factorial] using this

private theorem Taylm.aux_inRange_recip_factorial (j : ℕ) :
    Taylm.IsInRange (Taylm.step_recip (Taylm.step_factorial j : Interval 𝕋))
      (1 / (j.factorial : ℝ)) :=
  Taylm.aux_inRange_recip (Taylm.aux_inRange_factorial j) (by exact_mod_cast j.factorial_pos)

/-- `1 / P` for a certified sign. -/
private theorem Taylm.aux_inRange_inv {P : Interval 𝕋} {x : ℝ} (hx : Taylm.IsInRange P x)
    (hs : Taylm.step_isSigned P = true) : -- --- CONCL ---
    Taylm.IsInRange (Taylm.step_rangeInv P) (1 / x) := by -- --- PROOF ---
  unfold Taylm.step_rangeInv
  split_ifs with h
  · have hi := toReal_lt_of_ltStrict h
    rw [toReal_zero] at hi
    have h0 : 0 < x := hi.trans_le hx.1
    refine ⟨(divDown_le_div _ _ (h0.trans_le hx.2)).trans ?_, le_trans ?_ (div_le_divUp _ _ hi)⟩ <;>
      rw [toReal_one]
    · exact one_div_le_one_div_of_le h0 hx.2
    · exact one_div_le_one_div_of_le hi hx.1
  -- a negative range by its negation
  · have hi : toReal P.sup < 0 := by
      have := toReal_lt_of_ltStrict (((Bool.or_eq_true _ _).mp hs).resolve_left h)
      rwa [toReal_zero] at this
    have h0 : x < 0 := hx.2.trans_lt hi
    have n1 : 0 < toReal (neg P.sup) := by rw [toReal_neg]; linarith
    have n2 : 0 < toReal (neg P.inf) := by rw [toReal_neg]; linarith [hx.1]
    have a1 := div_le_divUp one (neg P.sup) n1
    have a2 := divDown_le_div one (neg P.inf) n2
    have e : 1 / x = -(1 / (-x)) := by rw [one_div_neg_eq_neg_one_div, neg_neg]
    simp only [Taylm.IsInRange, toReal_neg]
    rw [e, toReal_one, toReal_neg] at *
    refine ⟨neg_le_neg (le_trans ?_ a1), neg_le_neg (a2.trans ?_)⟩
    · exact one_div_le_one_div_of_le (by linarith) (by linarith [hx.2])
    · exact one_div_le_one_div_of_le (by linarith) (by linarith [hx.1])

private theorem Taylm.aux_inRange_powSquare : -- --- CONCL ---
    ∀ (fuel j : ℕ) (r : Option (Interval 𝕋)) (b : Interval 𝕋)
    (y x : ℝ), j ≤ fuel → (∀ R ∈ r, Taylm.IsInRange R y) → (r = none → y = 1) → Taylm.IsInRange b
        x →
    (1 ≤ j ∨ r ≠ none) → ∃ R
      ∈ Taylm.step_powSquare fuel r b j, Taylm.IsInRange R (y * x ^ j) := by -- --- PROOF ---
  intro fuel
  induction fuel with
  | zero =>
    intro j r b y x hj hr hn hb hne
    obtain rfl : j = 0 := by omega
    obtain ⟨R, hR⟩ := Option.ne_none_iff_exists'.mp (hne.resolve_left (by omega))
    exact ⟨R, hR, by simpa using hr R hR⟩
  | succ fuel ih =>
    intro j r b y x hj hr hn hb hne
    rw [Taylm.step_powSquare]
    -- no bit is left
    by_cases h0 : j = 0
    · subst h0
      rw [if_pos rfl]
      obtain ⟨R, hR⟩ := Option.ne_none_iff_exists'.mp (hne.resolve_left (by omega))
      exact ⟨R, hR, by simpa using hr R hR⟩
    rw [if_neg h0]
    have hb' : Taylm.IsInRange (if 1 < j then Taylm.step_rangeMul b b else b)
        (if 1 < j then x * x else x) := by
      split_ifs
      · exact Taylm.aux_inRange_mul hb hb
      · exact hb
    -- the result takes the base at a set bit
    by_cases ho : j % 2 = 1
    · obtain ⟨R, hR, h⟩ := ih (j / 2) (some ((r.map fun r => Taylm.step_rangeMul r b).getD b))
        (if 1 < j then Taylm.step_rangeMul b b else b) (y * x) (if 1 < j then x * x else x)
        (by omega) (fun R hR => by
          obtain rfl := Option.some.inj hR
          cases r with
          | none => simpa [hn rfl] using hb
          | some R => simpa using Taylm.aux_inRange_mul (hr R rfl) hb) (by simp) hb'
              (Or.inr (by simp))
      refine ⟨R, by simpa only [ho, if_true] using hR, ?_⟩
      convert h using 1
      split_ifs with hj1
      · rw [← sq, ← pow_mul, mul_assoc, ← pow_succ']; congr 2; omega
      · have : j = 1 := by omega
        subst this; simp
    -- an even count leaves the result
    · have hj2 : 1 < j := by omega
      obtain ⟨R, hR, h⟩ := ih (j / 2) r (if 1 < j then Taylm.step_rangeMul b b else b) y
        (if 1 < j then x * x else x) (by omega) hr hn hb' (Or.inl (by omega))
      refine ⟨R, by simpa only [ho, if_false] using hR, ?_⟩
      convert h using 1
      rw [if_pos hj2, ← sq, ← pow_mul]; congr 2; omega

private theorem Taylm.aux_inRange_pow {a : Interval 𝕋} {x : ℝ} (hx : Taylm.IsInRange a x)
    (j : ℕ) : -- --- CONCL ---
    Taylm.IsInRange (Taylm.step_rangePow a j) (x ^ j) := by -- --- PROOF ---
  unfold Taylm.step_rangePow
  by_cases h0 : j = 0
  · subst h0; simpa using Taylm.aux_inRange_one
  have H : ∀ c : 𝕋, Taylm.IsInRange ((Taylm.step_powSquare j none ⟨c, c⟩ j).getD ⟨one, one⟩)
      (toReal c ^ j) := fun c => by
    obtain ⟨R, hR, h⟩ := Taylm.aux_inRange_powSquare j j none ⟨c, c⟩ 1 (toReal c) le_rfl (by simp)
      (fun _ => rfl) (Taylm.aux_inRange_const c) (Or.inl (by omega))
    rw [Option.mem_def] at hR
    simpa [hR] using h
  have l := H a.inf
  have u := H a.sup
  simp only [if_neg h0]
  split_ifs with ho hz
  · have hodd : Odd j := Nat.odd_iff.mpr ho
    exact ⟨l.1.trans (hodd.pow_le_pow.mpr hx.1), (hodd.pow_le_pow.mpr hx.2).trans u.2⟩
  all_goals
    have he : Even j := Nat.even_iff.mpr (by omega)
    have hab : ∀ z : ℝ, z ^ j = |z| ^ j := fun z => by
      rw [← abs_pow, abs_of_nonneg (he.pow_nonneg z)]
    refine ⟨?_, ?_⟩
  · -- one side of `0`
    simp only [toReal_minimum]
    rcases (Bool.or_eq_true _ _).mp hz with h | h <;> have h := toReal_le_of_le h <;>
      rw [toReal_zero] at h
    · exact min_le_of_left_le (l.1.trans (pow_le_pow_left₀ h hx.1 j))
    · refine min_le_of_right_le (u.1.trans ?_)
      rw [hab, hab x]
      exact pow_le_pow_left₀ (abs_nonneg _) (by
        rw [abs_of_nonpos h, abs_of_nonpos (hx.2.trans h)]; linarith [hx.2]) j
  rotate_left
  · rw [toReal_zero]; exact he.pow_nonneg x
  all_goals
    -- the larger end above, on the side of `x`
    simp only [toReal_maximum]
    rcases le_total 0 x with h | h
    · exact le_max_of_le_right (le_trans (pow_le_pow_left₀ h hx.2 j) u.2)
    · refine le_max_of_le_left (le_trans ?_ l.2)
      rw [hab, hab (toReal a.inf)]
      exact pow_le_pow_left₀ (abs_nonneg _) (by
        rw [abs_of_nonpos h, abs_of_nonpos (hx.1.trans h)]; linarith [hx.1]) j


variable [ToRat 𝕋]

omit [ToRat 𝕋] in
private theorem Taylm.aux_div_le {a b c : ℝ} (ha : a ≤ 0) (hc : 0 < c) (h : c ≤ b) :
    a / c ≤ a / b := by
  rw [div_le_div_iff₀ hc (hc.trans_le h)]
  nlinarith

omit [ToRat 𝕋] in
/-- The ends of a range of `sin` or `cos`. -/
private theorem Taylm.aux_inRange_peaks {B T : Bool} {lower upper : 𝕋} {y : ℝ} (h1 : -1 ≤ y)
    (h2 : y ≤ 1)
    (hB : B = false → toReal lower ≤ y) (hT : T = false → y ≤ toReal upper) : -- --- CONCL ---
    Taylm.IsInRange ⟨if B then neg one else lower, if T then one else addUp upper zero⟩
        y := by -- --- PROOF ---
  constructor
  · cases B
    · exact hB rfl
    · simpa [toReal_neg, toReal_one] using h1
  · cases T
    · refine (hT rfl).trans (le_trans ?_ (add_le_addUp _ _))
      rw [toReal_zero, add_zero]
    · simpa [toReal_one] using h2

private theorem Taylm.aux_hasPeak_of {l h : 𝕋} {off : Interval 𝕋} {o : ℝ} (ho : Taylm.IsInRange off
    o) {m : ℤ}
    (h1 : toReal l ≤ o + m * (2 * Real.pi)) (h2 : o + m *
    (2 * Real.pi) ≤ toReal h) : -- --- CONCL ---
    Taylm.step_hasPeak l h off = true := by -- --- PROOF ---
  have hπ := Interval.piRange_mem (𝕋 := 𝕋)
  set π' := Interval.piRange (𝕋 := 𝕋) with hπ'
  unfold Taylm.step_hasPeak
  simp only [← hπ']
  split_ifs with hP
  · have hP := toReal_lt_of_ltStrict hP
    rw [toReal_zero] at hP
    have q1 : toReal (addDown π'.inf π'.inf) ≤ 2 * Real.pi := by
      linarith [addDown_le_add π'.inf π'.inf, hπ.1]
    have q2 : 2 * Real.pi ≤ toReal (addUp π'.sup π'.sup) := by
      linarith [add_le_addUp π'.sup π'.sup, hπ.2]
    have pp : (0 : ℝ) < 2 * Real.pi := by positivity
    have hs := pp.trans_le q2
    have ha : toReal (subDown l off.sup) ≤ m * (2 * Real.pi) := by
      linarith [subDown_le_sub l off.sup, ho.2]
    have hb : m * (2 * Real.pi) ≤ toReal (subUp h off.inf) := by
      linarith [sub_le_subUp h off.inf, ho.1]
    -- `m` lies between the two quotients
    have c1 : ((ToRat.toRat (minimum (divDown (subDown l off.sup) (addUp π'.sup π'.sup))
        (divDown (subDown l off.sup) (addDown π'.inf π'.inf))) : ℚ) : ℝ) ≤ m := by
      rw [ToRat.toReal_toRat, toReal_minimum]
      have hm : toReal (subDown l off.sup) / (2 * Real.pi) ≤ m := (div_le_iff₀ pp).mpr ha
      rcases le_total 0 (toReal (subDown l off.sup)) with h0 | h0
      · refine min_le_of_left_le ((divDown_le_div _ _ hs).trans (le_trans ?_ hm))
        exact div_le_div_of_nonneg_left h0 pp q2
      · refine min_le_of_right_le ((divDown_le_div _ _ hP).trans (le_trans ?_ hm))
        exact Taylm.aux_div_le h0 hP q1
    -- and below the upper one
    have c2 : (m : ℝ) ≤ ((ToRat.toRat (maximum (divUp (subUp h off.inf) (addUp π'.sup π'.sup))
        (divUp (subUp h off.inf) (addDown π'.inf π'.inf))) : ℚ) : ℝ) := by
      rw [ToRat.toReal_toRat, toReal_maximum]
      have hm : (m : ℝ) ≤ toReal (subUp h off.inf) / (2 * Real.pi) := (le_div_iff₀ pp).mpr hb
      rcases le_total 0 (toReal (subUp h off.inf)) with h0 | h0
      · refine le_max_of_le_right (hm.trans (le_trans ?_ (div_le_divUp _ _ hP)))
        exact div_le_div_of_nonneg_left h0 hP q1
      · refine le_max_of_le_left (hm.trans (le_trans ?_ (div_le_divUp _ _ hs)))
        exact Taylm.aux_div_le h0 pp q2
    rw [decide_eq_true_eq]
    exact (Int.ceil_le.mpr (by exact_mod_cast c1)).trans (Int.le_floor.mpr (by exact_mod_cast c2))
  · rfl

private theorem Taylm.aux_inRange_trig (p : ℕ) (cosine : Bool) {a : Interval 𝕋} {x : ℝ}
    (hx : Taylm.IsInRange a x) : -- --- CONCL ---
    Taylm.IsInRange (Taylm.step_rangeTrig p cosine a) (if cosine then Real.cos x else Real.sin
        x) := by -- --- PROOF ---
  have hπ := Interval.piRange_mem (𝕋 := 𝕋)
  set π' := Interval.piRange (𝕋 := 𝕋) with hπ'
  have hq : Taylm.IsInRange (⟨half π'.inf, half π'.sup⟩ : Interval 𝕋) (Real.pi / 2) := by
    simp only [Taylm.IsInRange, toReal_half]; constructor <;> linarith [hπ.1, hπ.2]
  set φ : ℝ := if cosine then Real.pi / 2 else 0 with hφ
  have hph : Taylm.IsInRange (if cosine then ⟨half π'.inf, half π'.sup⟩ else ⟨zero, zero⟩ : Interval
      𝕋)
      φ := by
    cases cosine
    · exact Taylm.aux_inRange_zero
    · exact hq
  -- the cosine is a sine a quarter later
  have hs : ∀ y : ℝ, (if cosine then Real.cos y else Real.sin y) = Real.sin (y + φ) := fun y => by
    cases cosine
    · simp [hφ]
    · simp [hφ, Real.sin_add_pi_div_two]
  have A1 := (addDown_le_add a.inf _).trans (add_le_add le_rfl hph.1)
  have B1 := (add_le_add le_rfl hph.2).trans (add_le_addUp a.sup _)
  have y1 : toReal a.inf + φ ≤ x + φ := by linarith [hx.1]
  have y2 : x + φ ≤ toReal a.sup + φ := by linarith [hx.2]
  unfold Taylm.step_rangeTrig
  simp only [← hπ']
  -- without a peak the ends bound the range
  have hr : -1 ≤ Real.sin (x + φ) ∧ Real.sin (x + φ) ≤ 1 :=
    ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
  rw [← hs] at hr
  refine Taylm.aux_inRange_peaks hr.1 hr.2 (fun hb => ?_) fun hb => ?_
  · have := Taylm.aux_min_le_sin y1 y2 fun m hm => by
      rw [Bool.or_eq_false_iff] at hb
      exact absurd (Taylm.aux_hasPeak_of (Taylm.aux_inRange_neg hq) (A1.trans hm.1) (hm.2.trans B1))
        (by rw [hb.2]; simp)
    rw [← hs, ← hs, ← hs] at this
    refine le_trans ?_ this
    cases cosine
    · simpa [toReal_minimum] using min_le_min (sinDown_le p a.inf) (sinDown_le p a.sup)
    · simpa [toReal_minimum] using min_le_min (cosDown_le p a.inf) (cosDown_le p a.sup)
  -- above, by the larger end
  · have := Taylm.aux_sin_le_max y1 y2 fun m hm => by
      rw [Bool.or_eq_false_iff] at hb
      exact absurd (Taylm.aux_hasPeak_of hq (A1.trans hm.1) (hm.2.trans B1)) (by rw [hb.2]; simp)
    rw [← hs, ← hs, ← hs] at this
    refine this.trans ?_
    cases cosine
    · simpa [toReal_maximum] using max_le_max (le_sinUp p a.inf) (le_sinUp p a.sup)
    · simpa [toReal_maximum] using max_le_max (le_cosUp p a.inf) (le_cosUp p a.sup)

omit [ToRat 𝕋] in
/-- An operation of `Interval` on one coordinate. -/
private theorem Taylm.aux_inRange_rangeOf {F : Interval (Vec 𝕋 1) → Interval (Vec 𝕋 1)} {g : ℝ → ℝ}
    {a : Interval 𝕋} (h : (fun x i => g (x i)) '' (⟨fun _ => a.inf, fun _ => a.sup⟩ :
      Interval (Vec 𝕋 1)).toSet ⊆ (F ⟨fun _ => a.inf, fun _ => a.sup⟩).toSet) {x : ℝ}
    (hx : Taylm.IsInRange a x) : Taylm.IsInRange (Taylm.step_rangeOf F a) (g x) := by
  have := h ⟨fun _ => x, fun i => ⟨hx.1, hx.2⟩, rfl⟩
  exact this 0

omit [ToRat 𝕋] in
private theorem Taylm.aux_inRange_shift {X : Interval 𝕋} {x : ℝ} (hx : Taylm.IsInRange X x)
    (j : ℕ) : -- --- CONCL ---
    Taylm.IsInRange (if j = 0 then X
      else
        ⟨addDown X.inf (half (Taylm.step_rangeMul (Taylm.step_int j) (Interval.piRange
            (𝕋 := 𝕋))).inf),
          addUp X.sup (half (Taylm.step_rangeMul (Taylm.step_int j) (Interval.piRange
              (𝕋 := 𝕋))).sup)⟩)
      (x + j * (Real.pi / 2)) := by -- --- PROOF ---
  split_ifs with h
  · subst h; simpa using hx
  · have := Taylm.aux_inRange_mul (Taylm.aux_inRange_int (𝕋 := 𝕋) j) Interval.piRange_mem
    refine ⟨(addDown_le_add _ _).trans ?_, le_trans ?_ (add_le_addUp _ _)⟩ <;>
      rw [toReal_half] <;> push_cast at this <;> linarith [this.1, this.2, hx.1, hx.2]

omit [ToRat 𝕋] in
private theorem Taylm.aux_inRange_inverseConst (j : ℕ) : -- --- CONCL ---
    Taylm.IsInRange (Taylm.step_inverseConst j : Interval 𝕋)
        (Taylm.aux_invConst j) := by -- --- PROOF ---
  induction j with
  | zero => simpa [Taylm.step_inverseConst, Taylm.aux_invConst] using Taylm.aux_inRange_one (𝕋 := 𝕋)
  | succ j ih =>
    refine Taylm.aux_inRange_mul ih ?_
    have := Taylm.aux_inRange_minus (Taylm.aux_inRange_const (neg (one : 𝕋)))
        (Taylm.aux_inRange_int (𝕋 := 𝕋) j)
    simpa [toReal_neg, toReal_one, Taylm.step_int] using this

omit [ToRat 𝕋] in
private theorem Taylm.aux_inRange_powNeg {X : Interval 𝕋} {x : ℝ} (hx : Taylm.IsInRange X x) {j : ℕ}
    (hs : Taylm.step_isSigned (Taylm.step_rangePow X j) = true) :
    Taylm.IsInRange (Taylm.step_rangePowNeg X j) (1 / x ^ j) := by
  have := Taylm.aux_inRange_mul (Taylm.aux_inRange_one (𝕋 := 𝕋)) (Taylm.aux_inRange_inv
      (Taylm.aux_inRange_pow hx j) hs)
  rwa [one_mul] at this

omit [ToRat 𝕋] in
private theorem Taylm.aux_belowPow {p : ℕ} {x : 𝕋}
    (h : Taylm.belowPow p x = true) : -- --- CONCL ---
    toReal x ≤ 2 ^ p / 2 := by -- --- PROOF ---
  have hh : ∀ (k : ℕ), toReal (half^[k] x) = toReal x / 2 ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', toReal_half, ih, pow_succ]; ring
  have := toReal_le_of_le h
  rw [hh, toReal_half, toReal_one, div_le_iff₀ (by positivity)] at this
  linarith

private theorem Taylm.aux_inRange_closedCoef {p k N j : ℕ} {f : Taylm.TaylorFunction}
    {X : Interval 𝕋}
    {y : ℝ} (hj : j ≤ N) (h : Taylm.IsInRange (Taylm.step_derivRange p k f X j)
        y) : -- --- CONCL ---
    Taylm.IsInRange ((Taylm.step_closedCoef p k f X N).getD j ⟨zero, zero⟩)
      (y / (j.factorial : ℝ)) := by -- --- PROOF ---
  have hl : j < (Taylm.step_closedCoef p k f X N).length := by
    simp [Taylm.step_closedCoef]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some, div_eq_mul_one_div]
  simp only [Taylm.step_closedCoef, List.getElem_map, List.getElem_range]
  exact Taylm.aux_inRange_timesZeroInf h (Taylm.aux_inRange_recip_factorial j)

omit [ToRat 𝕋] in
private theorem Taylm.aux_ne_zero_of_isDomain {p N : ℕ} {X : Interval 𝕋}
    (hd : Taylm.step_isDomain p .inverse X N = true) {x : ℝ}
    (hx : Taylm.IsInRange X x) : -- --- CONCL ---
    x ≠ 0 := by -- --- PROOF ---
  simp only [Taylm.step_isDomain, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hd
  intro h0
  have hp := Taylm.aux_inRange_pow hx 1
  rw [h0, zero_pow one_ne_zero] at hp
  rcases (Bool.or_eq_true _ _).mp (hd.2 0 (by omega)) with h | h <;>
    have h := toReal_lt_of_ltStrict h <;> rw [toReal_zero] at h
  · exact absurd hp.1 (not_le.mpr h)
  · exact absurd hp.2 (not_le.mpr h)

omit [ToRat 𝕋] in
/-- The two ends of `log`. -/
private theorem Taylm.aux_inRange_log {p k : ℕ} {X : Interval 𝕋} (h0 : 0 < toReal X.inf) {x : ℝ}
    (hx : Taylm.IsInRange X x) : -- --- CONCL ---
    Taylm.IsInRange (Taylm.step_rangeLog p k X) (Real.log x) := by -- --- PROOF ---
  have hx0 := h0.trans_le hx.1
  have hs := hx0.trans_le hx.2
  have l1 := Real.log_le_log h0 hx.1
  have l2 := Real.log_le_log hx0 hx.2
  unfold Taylm.step_rangeLog
  split
  · -- the format's own function
    next e he =>
      have h := (SoundFloatArithmetic.elemOverride_std e he).2.2.2.1
      exact ⟨(h X.inf h0).trans_le l1, l2.trans_eq (h X.sup hs).symm⟩
  · constructor <;> dsimp only <;> split_ifs with h
    · rw [Bool.and_eq_true] at h
      have h1 := toReal_le_of_le h.1
      rw [toReal_one] at h1
      exact (logDown_le p k _ h1 (Taylm.aux_belowPow h.2)).trans l1
    · exact (logDownPos_le _ _ _ h0).trans l1
    · -- through the reciprocal
      rw [Bool.and_eq_true] at h
      have h1 := toReal_le_of_le h.1
      have hd := divDown_le_div one X.sup hs
      rw [toReal_one] at h1 hd
      have h2 := logDown_le p k _ h1 (Taylm.aux_belowPow h.2)
      have h3 := Real.log_le_log (by linarith) hd
      rw [one_div, Real.log_inv] at h3
      rw [toReal_neg]
      linarith
    · exact l2.trans (le_logUp _ _ _ hs)

/-- The closed forms. -/
private theorem Taylm.aux_inRange_derivRange {p k N j : ℕ} {f : Taylm.TaylorFunction}
    {X : Interval 𝕋}
    (hf : f = .sin ∨ f = .cos ∨ f = .exp ∨ f = .sinh ∨ f = .cosh ∨ f = .log ∨ f = .inverse)
    (hd : Taylm.step_isDomain p f X N = true) (hj : j ≤ N) {x : ℝ}
    (hx : Taylm.IsInRange X x) : -- --- CONCL ---
    Taylm.IsInRange (Taylm.step_derivRange p k f X j) (iteratedDeriv j f.real
        x) := by -- --- PROOF ---
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [Taylm.step_derivRange, Taylm.TaylorFunction.real, iteratedDeriv_sin_eq]
    simpa using Taylm.aux_inRange_trig p false (Taylm.aux_inRange_shift hx j)
  · simp only [Taylm.step_derivRange, Taylm.TaylorFunction.real, iteratedDeriv_cos_eq]
    simpa using Taylm.aux_inRange_trig p true (Taylm.aux_inRange_shift hx j)
  · simp only [Taylm.step_derivRange, Taylm.TaylorFunction.real, Taylm.aux_iteratedDeriv_exp]
    exact ⟨(expDown_le p _).trans (Real.exp_le_exp.mpr hx.1),
      (Real.exp_le_exp.mpr hx.2).trans (le_expUp p _ (Taylm.aux_belowPow hd))⟩
  -- the hyperbolic functions
  iterate 2
    simp only [Taylm.step_isDomain, Bool.and_eq_true] at hd
    have h1 := Taylm.aux_belowPow hd.1
    have h2 := Taylm.aux_belowPow hd.2
    rw [toReal_neg] at h2
    have hs := Taylm.aux_inRange_rangeOf (Interval.sinh_outer p (⟨fun _ => X.inf, fun _ => X.sup⟩ :
      Interval (Vec 𝕋 1)) fun _ => ⟨h1, h2⟩) hx
    have hc := Taylm.aux_inRange_rangeOf (Interval.cosh_outer p (⟨fun _ => X.inf, fun _ => X.sup⟩ :
      Interval (Vec 𝕋 1)) fun _ => ⟨h1, h2⟩) hx
    simp only [Taylm.step_derivRange, Taylm.TaylorFunction.real,
        (Taylm.aux_iteratedDeriv_sinh_cosh j x).1,
      (Taylm.aux_iteratedDeriv_sinh_cosh j x).2]
    split_ifs
    · first | exact hs | exact hc
    · first | exact hc | exact hs
  -- the logarithm
  · simp only [Taylm.step_isDomain, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hd
    have h0 : 0 < toReal X.inf := by
      have := toReal_lt_of_ltStrict (by simpa using hd.1); rwa [toReal_zero] at this
    have hx0 : 0 < x := h0.trans_le hx.1
    simp only [Taylm.step_derivRange, Taylm.TaylorFunction.real]
    split_ifs with hj0
    · subst hj0
      rw [iteratedDeriv_zero]
      exact Taylm.aux_inRange_log h0 hx
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [Taylm.aux_iteratedDeriv_log_eq i hx0]
      exact Taylm.aux_inRange_mul (Taylm.aux_inRange_powNeg hx (hd.2 i (by omega)))
        (Taylm.aux_inRange_inverseConst i)
  · have hne := Taylm.aux_ne_zero_of_isDomain hd hx
    simp only [Taylm.step_isDomain, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hd
    have h1 := hd.2 j (by omega)
    simp only [Taylm.step_derivRange, Taylm.TaylorFunction.real]
    rw [Taylm.aux_iteratedDeriv_inv_eq j hne]
    exact Taylm.aux_inRange_mul (Taylm.aux_inRange_powNeg hx h1) (Taylm.aux_inRange_inverseConst j)


/-- Taylor coefficient ranges, entry by entry. -/
private def Taylm.aux_HasCoeffs (L : List (Interval 𝕋)) (n : ℕ) (A : ℕ → ℝ) : Prop :=
  L.length = n ∧ ∀ j < n, Taylm.IsInRange (L.getD j ⟨zero, zero⟩) (A j)

omit [ToRat 𝕋] in
private theorem Taylm.aux_HasCoeffs.snoc {L : List (Interval 𝕋)} {n : ℕ} {A : ℕ → ℝ}
    (h : Taylm.aux_HasCoeffs L n A) {I : Interval 𝕋} (hI : Taylm.IsInRange I
        (A n)) : -- --- CONCL ---
    Taylm.aux_HasCoeffs (L ++ [I]) (n + 1) A := by -- --- PROOF ---
  refine ⟨by simp [h.1], fun j hj => ?_⟩
  rw [List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_ge j n with hl | hl
  · rw [List.getElem?_append_left (by rw [h.1]; exact hl), ← List.getD_eq_getElem?_getD]
    exact h.2 j hl
  · obtain rfl : j = n := by omega
    rw [List.getElem?_append_right (by rw [h.1]), h.1]
    simpa using hI

omit [ToRat 𝕋] in
private theorem Taylm.aux_HasCoeffs.single {I : Interval 𝕋} {A : ℕ → ℝ} (hI : Taylm.IsInRange I
    (A 0)) :
    Taylm.aux_HasCoeffs [I] 1 A :=
  ⟨rfl, fun j hj => by obtain rfl : j = 0 := by omega
                       simpa using hI⟩

omit [ToRat 𝕋] in
/-- A loop of sums. -/
private theorem Taylm.aux_inRange_foldl {f : Interval 𝕋 → ℕ → Interval 𝕋} {a : ℕ → ℝ} (n : ℕ)
    (hf : ∀ s x i, i < n → Taylm.IsInRange s x → Taylm.IsInRange (f s i) (x + a i))
    {s : Interval 𝕋} {x : ℝ} (hs : Taylm.IsInRange s x) : -- --- CONCL ---
    Taylm.IsInRange ((List.range n).foldl f s) (x + ∑ i ∈ Finset.range n,
        a i) := by -- --- PROOF ---
  induction n with
  | zero => simpa using hs
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, Finset.sum_range_succ, ← add_assoc]
    exact hf _ _ n (Nat.lt_succ_self n) (ih fun s x i hi => hf s x i (by omega))

omit [ToRat 𝕋] in
private theorem Taylm.aux_inRange_square {a : Interval 𝕋} {x : ℝ}
    (hx : Taylm.IsInRange a x) : -- --- CONCL ---
    Taylm.IsInRange (Taylm.step_coefSquare a) (x * x) := by -- --- PROOF ---
  unfold Taylm.step_coefSquare
  split_ifs with h1 h2
  · have h := toReal_le_of_le h1
    rw [toReal_zero] at h
    exact ⟨(mulDown_le_mul _ _).trans (mul_self_le_mul_self h hx.1),
      (mul_self_le_mul_self (h.trans hx.1) hx.2).trans (mul_le_mulUp _ _)⟩
  · have h := toReal_le_of_le h2
    rw [toReal_zero] at h
    exact ⟨(mulDown_le_mul _ _).trans (by nlinarith [hx.1, hx.2]),
      le_trans (by nlinarith [hx.1, hx.2]) (mul_le_mulUp _ _)⟩
  · refine ⟨by rw [toReal_zero]; exact mul_self_nonneg x, ?_⟩
    rw [toReal_maximum]
    rcases le_total 0 x with h | h
    · exact le_max_of_le_right ((mul_self_le_mul_self h hx.2).trans (mul_le_mulUp _ _))
    · exact le_max_of_le_left (le_trans (by nlinarith [hx.1]) (mul_le_mulUp _ _))

omit [ToRat 𝕋] in
private theorem Taylm.aux_inRange_tanSquare {t : List (Interval 𝕋)} {A : ℕ → ℝ} {m : ℕ}
    (h : Taylm.aux_HasCoeffs t (m + 1) A) : -- --- CONCL ---
    Taylm.IsInRange (Taylm.step_tanSquare t m) (∑ i ∈ Finset.range (m
      + 1), A i * A (m - i)) := by -- --- PROOF ---
  rw [Taylm.aux_sum_mul_reflect]
  refine Taylm.aux_inRange_foldl _ (fun s x i hi hs => ?_) ?_
  · exact Taylm.aux_inRange_plus hs (Taylm.aux_inRange_timesZeroInf (Taylm.aux_inRange_timesZeroInf
      (h.2 i (by omega)) (h.2 (m - i) (by omega))) Taylm.aux_inRange_two)
  · split_ifs
    · exact Taylm.aux_inRange_square (h.2 (m / 2) (by omega))
    · exact Taylm.aux_inRange_zero

omit [ToRat 𝕋] in
private theorem Taylm.aux_inRange_recip_nat (m : ℕ) (hm : 1 ≤ m) :
    Taylm.IsInRange (Taylm.step_recip (Taylm.step_int (m : ℤ) : Interval 𝕋)) (1 / (m : ℝ)) :=
  Taylm.aux_inRange_recip (by simpa using Taylm.aux_inRange_int (𝕋 := 𝕋) m) (by exact_mod_cast hm)

omit [ToRat 𝕋] in
/-- The recurrence loop of `tan` and `tanh`. -/
private theorem Taylm.aux_hasCoeffs_riccati {sign : 𝕋} {t₀ : Interval 𝕋} {A : ℕ → ℝ}
    (h₀ : Taylm.IsInRange t₀ (A 0))
    (hA : ∀ m, A (m + 1) = ((∑ i ∈ Finset.range (m + 1), A i * A (m - i)) * toReal sign
      + (if m = 0 then 1 else 0)) * (1 / ((m + 1 : ℕ) : ℝ))) (N : ℕ) : -- --- CONCL ---
    Taylm.aux_HasCoeffs ((List.range N).foldl (fun t m =>
      let v := Taylm.step_coefPlus (Taylm.timesZeroInf (Taylm.step_tanSquare t m) ⟨sign, sign⟩)
        (if m = 0 then ⟨one, one⟩ else ⟨zero, zero⟩)
      t ++ [Taylm.timesZeroInf v (Taylm.step_recip (Taylm.step_int (m + 1 : ℕ)))]) [t₀])
      (N + 1) A := by -- --- PROOF ---
  induction N with
  | zero => exact Taylm.aux_HasCoeffs.single h₀
  | succ N ih =>
    rw [List.range_succ, List.foldl_append]
    refine ih.snoc ?_
    rw [hA]
    refine Taylm.aux_inRange_timesZeroInf (Taylm.aux_inRange_plus (Taylm.aux_inRange_timesZeroInf
      (Taylm.aux_inRange_tanSquare ih) (Taylm.aux_inRange_const sign)) ?_)
      (Taylm.aux_inRange_recip_nat (N + 1) (by omega))
    split_ifs
    · exact Taylm.aux_inRange_one
    · exact Taylm.aux_inRange_zero

omit [ToRat 𝕋] in
/-- The ends of a range of `tan`. -/
private theorem Taylm.aux_inRange_tan {p N : ℕ} {X : Interval 𝕋} (hd : Taylm.step_isDomain p .tan
    X N = true)
    {x : ℝ} (hx : Taylm.IsInRange X x) : -- --- CONCL ---
    Taylm.IsInRange (if ltStrict zero (cosDown p X.inf) then ⟨tanDown p X.inf, tanUp p X.sup⟩
      else ⟨tanDownNeg p X.inf, tanUpNeg p X.sup⟩ : Interval 𝕋) (Real.tan x)
        ∧ Real.cos x ≠ 0 := by -- --- PROOF ---
  simp only [Taylm.step_isDomain, Bool.and_eq_true, Bool.or_eq_true] at hd
  obtain ⟨hw, hc⟩ := hd
  have hw := toReal_lt_of_ltStrict hw
  have hlu := hx.1.trans hx.2
  have hw' : toReal X.sup - toReal X.inf < Real.pi := by
    linarith [sub_le_subUp X.sup X.inf, (Interval.piRange_mem (𝕋 := 𝕋)).1]
  have c1 := cosDown_le p X.inf
  have c2 := cosDown_le p X.sup
  have c3 := le_cosUp p X.inf
  have c4 := le_cosUp p X.sup
  -- the cosine is positive at both ends, or negative
  rcases hc with hc | hc
  · have h1 := toReal_lt_of_ltStrict hc.1
    have h2 := toReal_lt_of_ltStrict hc.2
    rw [toReal_zero] at h1 h2
    obtain ⟨k, k1, k2⟩ := Taylm.aux_exists_tan_arch hlu hw' (Or.inl ⟨by linarith, by linarith⟩)
    obtain ⟨m1, m2, m3⟩ := Taylm.aux_tan_mono_arch k1 k2 hx.1 hx.2
    rw [if_pos hc.1]
    exact ⟨⟨(tanDown_le p _ h1).trans m1, m2.trans (le_tanUp p _ h2)⟩, m3⟩
  · have h1 := toReal_lt_of_ltStrict hc.1
    have h2 := toReal_lt_of_ltStrict hc.2
    rw [toReal_zero] at h1 h2
    obtain ⟨k, k1, k2⟩ := Taylm.aux_exists_tan_arch hlu hw' (Or.inr ⟨by linarith, by linarith⟩)
    obtain ⟨m1, m2, m3⟩ := Taylm.aux_tan_mono_arch k1 k2 hx.1 hx.2
    -- the cosine is negative at the lower end
    rw [if_neg fun h => by
      have := toReal_lt_of_ltStrict h
      rw [toReal_zero] at this
      linarith]
    exact ⟨⟨(tanDownNeg_le p _ h1).trans m1, m2.trans (le_tanUpNeg p _ h2)⟩, m3⟩

omit [ToRat 𝕋] in
private theorem Taylm.aux_hasCoeffs_tan {p N : ℕ} {X : Interval 𝕋} (hd : Taylm.step_isDomain p
    .tan X N = true)
    {x : ℝ} (hx : Taylm.IsInRange X x) (M : ℕ) : -- --- CONCL ---
    Taylm.aux_HasCoeffs (Taylm.step_tanCoef p false X M) (M + 1)
      fun j => iteratedDeriv j Real.tan x / (j.factorial : ℝ) := by -- --- PROOF ---
  obtain ⟨ht, hc⟩ := Taylm.aux_inRange_tan hd hx
  refine Taylm.aux_hasCoeffs_riccati (sign := one) (by simpa using ht) (fun m => ?_) M
  rw [toReal_one]
  refine Taylm.aux_taylorCoeff_riccati (fun m => Real.contDiffAt_tan.mpr hc) ?_ m
  filter_upwards [Real.continuous_cos.continuousAt.eventually_ne hc] with y hy
  refine (Real.hasDerivAt_tan hy).congr_deriv ?_
  rw [one_mul, Real.tan_eq_sin_div_cos]
  field_simp
  exact (Real.cos_sq_add_sin_sq y).symm

omit [ToRat 𝕋] in
private theorem Taylm.aux_hasCoeffs_tanh {p N : ℕ} {X : Interval 𝕋}
    (hd : Taylm.step_isDomain p .tanh X N = true) {x : ℝ} (hx : Taylm.IsInRange X x)
    (M : ℕ) : -- --- CONCL ---
    Taylm.aux_HasCoeffs (Taylm.step_tanCoef p true X M) (M + 1)
      fun j => iteratedDeriv j Real.tanh x / (j.factorial : ℝ) := by -- --- PROOF ---
  have ht := Taylm.aux_inRange_rangeOf (Interval.tanh_outer p (⟨fun _ => X.inf, fun _ => X.sup⟩ :
      Interval (Vec 𝕋 1)) fun _ => Taylm.aux_belowPow hd) hx
  refine Taylm.aux_hasCoeffs_riccati (sign := neg one) (by simpa using ht) (fun m => ?_) M
  rw [toReal_neg, toReal_one]
  refine Taylm.aux_taylorCoeff_riccati (fun m => contDiff_tanh.contDiffAt) ?_ m
  exact Filter.Eventually.of_forall fun y => (hasDerivAt_tanh y).congr_deriv (by ring)

omit [ToRat 𝕋] in
private theorem Taylm.aux_inRange_sqrtConst (j : ℕ) : -- --- CONCL ---
    Taylm.IsInRange (Taylm.step_sqrtConst j : Interval 𝕋) (Taylm.aux_sqrtConst
        j) := by -- --- PROOF ---
  induction j with
  | zero => simpa [Taylm.step_sqrtConst, Taylm.aux_sqrtConst] using Taylm.aux_inRange_one (𝕋 := 𝕋)
  | succ j ih =>
    refine Taylm.aux_inRange_mul ih ?_
    have := Taylm.aux_inRange_minus (Taylm.aux_inRange_const (half (one : 𝕋)))
        (Taylm.aux_inRange_int (𝕋 := 𝕋) j)
    simpa [toReal_half, toReal_one, Taylm.step_int] using this

omit [ToRat 𝕋] in
private theorem Taylm.aux_inRange_powRun (c : 𝕋) (j : ℕ) :
    Taylm.IsInRange (Taylm.step_powRun c j) (toReal c ^ j) := by
  induction j with
  | zero => simpa [Taylm.step_powRun] using Taylm.aux_inRange_one (𝕋 := 𝕋)
  | succ j ih => rw [pow_succ]; exact Taylm.aux_inRange_mul ih (Taylm.aux_inRange_const c)

omit [ToRat 𝕋] in
private theorem Taylm.aux_inRange_sqrtRange {p j : ℕ} {X : Interval 𝕋} (h0 : 0 < toReal X.inf)
    (hp : 0 < toReal (Taylm.step_powRun X.inf j).inf) {x : ℝ}
    (hx : Taylm.IsInRange X x) : -- --- CONCL ---
    Taylm.IsInRange (if j = 0 then ⟨sqrtDownCora p X.inf, sqrtUp p X.sup⟩
      else ⟨divDown (sqrtDownCora p X.sup) (Taylm.step_powRun X.sup j).sup,
        divUp (sqrtUp p X.inf) (Taylm.step_powRun X.inf j).inf⟩ : Interval 𝕋)
      (Real.sqrt x / x ^ j) := by -- --- PROOF ---
  have hx0 := h0.trans_le hx.1
  have hs := hx0.trans_le hx.2
  split_ifs with hj
  · subst hj
    rw [pow_zero, div_one]
    exact ⟨(sqrtDownCora_le p _).trans (Real.sqrt_le_sqrt hx.1),
      (Real.sqrt_le_sqrt hx.2).trans (le_sqrtUp p _)⟩
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have r1 := Taylm.aux_inRange_powRun X.inf (i + 1)
  have r2 := Taylm.aux_inRange_powRun X.sup (i + 1)
  have p1 : 0 < toReal X.sup ^ (i + 1) := by positivity
  -- the quotient falls from the lower end to the upper
  constructor
  · refine (divDown_le_div _ _ (p1.trans_le r2.2)).trans ?_
    refine le_trans ?_ (Taylm.aux_sqrt_div_pow_anti hx0 hx.2 i)
    have a1 := sqrtDownCora_le p X.sup
    calc toReal (sqrtDownCora p X.sup) / _
        ≤ Real.sqrt (toReal X.sup) / toReal (Taylm.step_powRun X.sup (i + 1)).sup := by
          gcongr; exact (p1.trans_le r2.2).le
      _ ≤ _ := div_le_div_of_nonneg_left (Real.sqrt_nonneg _) p1 r2.2
  -- above, at the lower end
  · refine le_trans (Taylm.aux_sqrt_div_pow_anti h0 hx.1 i) (le_trans ?_ (div_le_divUp _ _ hp))
    calc Real.sqrt (toReal X.inf) / toReal X.inf ^ (i + 1)
        ≤ Real.sqrt (toReal X.inf) / toReal (Taylm.step_powRun X.inf (i + 1)).inf :=
          div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hp r1.1
      _ ≤ _ := by gcongr; exact le_sqrtUp p _

omit [ToRat 𝕋] in
private theorem Taylm.aux_inRange_sqrtCoef {p N j : ℕ} {X : Interval 𝕋}
    (hd : Taylm.step_isDomain p .sqrt X N = true) (hj : j ≤ N) {x : ℝ}
    (hx : Taylm.IsInRange X x) : -- --- CONCL ---
    0 < x ∧ Taylm.IsInRange ((Taylm.step_sqrtCoef p X N).getD j ⟨zero, zero⟩)
      (iteratedDeriv j Real.sqrt x / (j.factorial : ℝ)) := by -- --- PROOF ---
  simp only [Taylm.step_isDomain, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hd
  have h0 := toReal_lt_of_ltStrict hd.1
  have hp := toReal_lt_of_ltStrict (hd.2 j (by omega))
  rw [toReal_zero] at h0 hp
  have hx0 := h0.trans_le hx.1
  have hl : j < (Taylm.step_sqrtCoef p X N).length := by simp [Taylm.step_sqrtCoef]; omega
  refine ⟨hx0, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some,
    div_eq_mul_one_div, Taylm.aux_iteratedDeriv_sqrt_eq j hx0]
  simp only [Taylm.step_sqrtCoef, List.getElem_map, List.getElem_range]
  exact Taylm.aux_inRange_timesZeroInf (Taylm.aux_inRange_timesZeroInf
    (Taylm.aux_inRange_sqrtRange h0 hp hx) (Taylm.aux_inRange_sqrtConst j))
        (Taylm.aux_inRange_recip_factorial j)

private theorem Taylm.aux_inRange_atanCoef {p k N j : ℕ} {X : Interval 𝕋} (hj : j ≤ N) {x : ℝ}
    (hx : Taylm.IsInRange X x) : -- --- CONCL ---
    Taylm.IsInRange ((Taylm.step_atanCoef p k X N).getD j ⟨zero, zero⟩)
      (iteratedDeriv j Real.arctan x / (j.factorial : ℝ)) := by -- --- PROOF ---
  have ht := Taylm.aux_inRange_rangeOf (Interval.atan_outer p k (⟨fun _ => X.inf, fun _ => X.sup⟩ :
      Interval (Vec 𝕋 1))) hx
  cases j with
  | zero => simpa [Taylm.step_atanCoef] using ht
  | succ i =>
    rw [Taylm.aux_iteratedDeriv_arctan_eq, List.getD_eq_getElem?_getD]
    simp only [Taylm.step_atanCoef, List.getElem?_cons_succ, List.getElem?_map,
      List.getElem?_range (show i < N by omega), Option.map_some, Option.getD_some]
    -- the ranges of `cos t` and of `t + π/2`
    have hc := Taylm.aux_inRange_trig p true ht
    rw [if_pos rfl] at hc
    have hπ := Interval.piRange_mem (𝕋 := 𝕋)
    obtain ⟨q, hq⟩ : ∃ q : Interval 𝕋, q = ⟨half (Interval.piRange (𝕋 := 𝕋)).inf,
      half (Interval.piRange (𝕋 := 𝕋)).sup⟩ := ⟨_, rfl⟩
    have hs := Taylm.aux_inRange_plus ht (b := q)
      (y := Real.pi / 2) (by
        rw [hq]; simp only [Taylm.IsInRange, toReal_half]
        constructor <;> linarith [hπ.1, hπ.2])
    have e : (i.factorial : ℝ) * (Real.cos (Real.arctan x) ^ (i + 1)
          * Real.sin ((i + 1) * (Real.arctan x + Real.pi / 2))) / ((i + 1).factorial : ℝ)
        = Real.cos (Real.arctan x) ^ (i + 1)
          * Real.sin ((Real.arctan x + Real.pi / 2) * ((i + 1 : ℕ) : ℝ))
          * (1 / ((i + 1 : ℕ) : ℝ)) := by
      -- the factorials leave `1 / j`
      rw [Nat.factorial_succ, mul_comm ((i : ℝ) + 1)]
      have : (i.factorial : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
    rw [e]
    refine Taylm.aux_inRange_timesZeroInf (Taylm.aux_inRange_timesZeroInf ?_ ?_)
      (Taylm.aux_inRange_recip_nat (i + 1) (by omega))
    · split_ifs with h1
      · obtain rfl : i = 0 := by omega
        simpa using hc
      · exact Taylm.aux_inRange_pow hc (i + 1)
    -- the sine of `j (t + π/2)`
    · have h2 : Taylm.IsInRange (if i + 1 = 1 then
          Taylm.step_coefPlus (Taylm.step_rangeOf (Interval.atan p k) X) q
          else Taylm.step_rangeMul (Taylm.step_coefPlus
            (Taylm.step_rangeOf (Interval.atan p k) X) q) (Taylm.step_int ((i + 1 : ℕ) : ℤ)))
          ((Real.arctan x + Real.pi / 2) * ((i + 1 : ℕ) : ℝ)) := by
        split_ifs with h1
        · obtain rfl : i = 0 := by omega
          simpa using hs
        · have hi : Taylm.IsInRange (Taylm.step_int ((i + 1 : ℕ) : ℤ) : Interval 𝕋)
              ((i + 1 : ℕ) : ℝ) := by
            simpa using Taylm.aux_inRange_int (𝕋 := 𝕋) ((i + 1 : ℕ) : ℤ)
          exact Taylm.aux_inRange_mul hs hi
      subst hq
      simpa [Taylm.step_coefPlus] using Taylm.aux_inRange_trig p false h2


omit [ToRat 𝕋] in
private theorem Taylm.aux_inRange_coefDiv {a b : Interval 𝕋} {x y : ℝ} (hx : Taylm.IsInRange a x)
    (hy : Taylm.IsInRange b y) (hb : 0 < toReal b.inf) : -- --- CONCL ---
    Taylm.IsInRange (Taylm.step_coefDiv a b) (x / y) := by -- --- PROOF ---
  have hy0 := hb.trans_le hy.1
  have hs := hy0.trans_le hy.2
  simp only [Taylm.IsInRange, Taylm.step_coefDiv, toReal_minimum, toReal_maximum]
  constructor
  -- below, by the sign of the lower end
  · have hd : toReal a.inf / y ≤ x / y := by gcongr; exact hx.1
    refine le_trans ?_ hd
    rcases le_total 0 (toReal a.inf) with h | h
    · refine min_le_of_left_le (min_le_of_left_le (min_le_of_right_le ?_))
      exact (divDown_le_div _ _ hs).trans (div_le_div_of_nonneg_left h hy0 hy.2)
    · refine min_le_of_left_le (min_le_of_left_le (min_le_of_left_le ?_))
      refine (divDown_le_div _ _ hb).trans ?_
      rw [div_le_div_iff₀ hb hy0]; nlinarith [hy.1]
  -- above, by the sign of the upper end
  · have hd : x / y ≤ toReal a.sup / y := by gcongr; exact hx.2
    refine hd.trans ?_
    rcases le_total 0 (toReal a.sup) with h | h
    · refine le_max_of_le_left (le_max_of_le_right ?_)
      exact (div_le_div_of_nonneg_left h hb hy.1).trans (div_le_divUp _ _ hb)
    · refine le_max_of_le_right (le_trans ?_ (div_le_divUp _ _ hs))
      rw [div_le_div_iff₀ hy0 hs]; nlinarith [hy.2]

omit [ToRat 𝕋] in
private theorem Taylm.aux_hasCoeffs_asin {p k N : ℕ} {X : Interval 𝕋}
    (hd : Taylm.step_isDomain p .asin X N = true) {x : ℝ} (hx : Taylm.IsInRange X x)
    (M : ℕ) : -- --- CONCL ---
    x ∈ Set.Ioo (-1 : ℝ) 1 ∧ Taylm.aux_HasCoeffs (Taylm.step_asinCoef p k X M) (M + 1)
      fun j => iteratedDeriv j Real.arcsin x / (j.factorial : ℝ) := by -- --- PROOF ---
  simp only [Taylm.step_isDomain, Bool.and_eq_true] at hd
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hd
  have h1 := toReal_lt_of_ltStrict h1
  have h2 := toReal_lt_of_ltStrict h2
  have h3 := toReal_lt_of_ltStrict h3
  have h4 := toReal_lt_of_ltStrict h4
  rw [toReal_neg, toReal_one] at h1
  rw [toReal_one] at h2
  rw [toReal_zero] at h3 h4
  have hI : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨h1.trans_le hx.1, hx.2.trans_lt h2⟩
  refine ⟨hI, ?_⟩
  set W := fun j => iteratedDeriv j (fun y : ℝ => Real.sqrt (1 - y ^ 2)) x / (j.factorial : ℝ)
    with hW
  set B := fun j => iteratedDeriv j (fun y : ℝ => (Real.sqrt (1 - y ^ 2))⁻¹) x
      / (j.factorial : ℝ) with hB
  -- the start values
  have hg₀ : Taylm.IsInRange (Taylm.step_asinRoot p X).1 (1 - x ^ 2) :=
    Taylm.aux_inRange_minus Taylm.aux_inRange_one (Taylm.aux_inRange_pow hx 2)
  -- the root `w₀`
  have hw₀ : Taylm.IsInRange (Taylm.step_asinRoot p X).2 (W 0) := by
    simp only [hW, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    exact ⟨(sqrtDownCora_le p _).trans (Real.sqrt_le_sqrt hg₀.1),
      (Real.sqrt_le_sqrt hg₀.2).trans (le_sqrtUp p _)⟩
  have hb₀ : Taylm.IsInRange (Taylm.step_coefDiv ⟨one, one⟩ (Taylm.step_asinRoot p X).2) (B 0) := by
    have := Taylm.aux_inRange_coefDiv (Taylm.aux_inRange_one (𝕋 := 𝕋)) hw₀ h3
    simpa [hW, hB] using this
  have ha₀ := Taylm.aux_inRange_rangeOf (Interval.asin_outer p k (⟨fun _ => X.inf, fun _ => X.sup⟩ :
      Interval (Vec 𝕋 1))) hx
  -- the series of `1 - x²`
  have hg : ∀ m, Taylm.IsInRange (([(Taylm.step_asinRoot p X).1,
      Taylm.timesZeroInf X ⟨neg (addUp one one), neg (addDown one one)⟩, ⟨neg one, neg one⟩] :
      List (Interval 𝕋)).getD m ⟨zero, zero⟩)
      (if m = 0 then 1 - x ^ 2 else if m = 1 then x * (-2) else if m = 2 then -1 else
          0) := fun m => by
    match m with
    | 0 => simpa using hg₀
    | 1 => simpa using Taylm.aux_inRange_timesZeroInf hx (Taylm.aux_inRange_neg
        Taylm.aux_inRange_two)
    | 2 => simpa using Taylm.aux_inRange_neg (Taylm.aux_inRange_one (𝕋 := 𝕋))
    | m + 3 => simpa using Taylm.aux_inRange_zero (𝕋 := 𝕋)
  obtain ⟨G, hG⟩ : ∃ G : List (Interval 𝕋), G = [(Taylm.step_asinRoot p X).1,
      Taylm.timesZeroInf X ⟨neg (addUp one one), neg (addDown one one)⟩, ⟨neg one, neg one⟩] :=
    ⟨_, rfl⟩
  rw [← hG] at hg
  -- the three lists after `M` steps
  suffices H : ∀ M, let L := (List.range M).foldl (fun (acc : List (Interval 𝕋)
      × List (Interval 𝕋) × List (Interval 𝕋)) m' => Taylm.step_asinNext (Taylm.step_asinRoot p X).2
        G acc (m' + 1)) ([(Taylm.step_asinRoot p X).2],
          [Taylm.step_coefDiv ⟨one, one⟩ (Taylm.step_asinRoot p X).2],
          [Taylm.step_rangeOf (Interval.asin p k) X])
      Taylm.aux_HasCoeffs L.1 (M + 1) W ∧ Taylm.aux_HasCoeffs L.2.1 (max M 1) B ∧
        Taylm.aux_HasCoeffs L.2.2 (M + 1) fun j => iteratedDeriv j Real.arcsin x /
            (j.factorial : ℝ) from by
    have := (H M).2.2
    rw [hG] at this
    exact this
  intro M
  induction M with
  | zero =>
    exact ⟨Taylm.aux_HasCoeffs.single hw₀, Taylm.aux_HasCoeffs.single hb₀,
      Taylm.aux_HasCoeffs.single (by simpa using ha₀)⟩
  | succ M ih =>
    rw [List.range_succ, List.foldl_append]
    generalize (List.range M).foldl _ _ = acc at ih ⊢
    obtain ⟨hw, hb, ha⟩ := ih
    -- `w_(M + 1)`
    have hw' := hw.snoc (I := Taylm.step_coefDiv ((List.range M).foldl (fun s i =>
        let q := Taylm.timesZeroInf (_ : Interval 𝕋) (_ : Interval 𝕋)
        ⟨subDown s.inf q.sup, subUp s.sup q.inf⟩) (_ : Interval 𝕋)) _) (by
      rw [show W (M + 1) = _ from Taylm.aux_taylorCoeff_root hI (M + 1) (by omega)]
      refine Taylm.aux_inRange_coefDiv ?_ (Taylm.aux_inRange_timesZeroInf hw₀
          Taylm.aux_inRange_two) h4
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      refine Taylm.aux_inRange_foldl M (fun s y i hi hs => ?_) (hg (M + 1))
      rw [← sub_eq_add_neg]
      exact Taylm.aux_inRange_minus hs (Taylm.aux_inRange_timesZeroInf (hw.2 (i + 1) (by omega))
        (hw.2 (M + 1 - (i + 1)) (by omega))))
    -- `b_M`, for `M = 0` the start value
    have hb' : Taylm.aux_HasCoeffs (Taylm.step_asinNext (Taylm.step_asinRoot p X).2 G acc
        (M + 1)).2.1
        (M + 1) B := by
      rcases Nat.eq_zero_or_pos M with rfl | hM
      · exact hb
      rw [max_eq_left hM] at hb
      simp only [Taylm.step_asinNext, if_pos (show 1 < M + 1 by omega)]
      refine hb.snoc ?_
      rw [show B M = _ from Taylm.aux_taylorCoeff_root_inv hI M hM]
      refine Taylm.aux_inRange_coefDiv (Taylm.aux_inRange_neg ?_) hw₀ h3
      have := Taylm.aux_inRange_foldl (f := fun r i => Taylm.step_coefPlus r (Taylm.timesZeroInf
        (_ : Interval 𝕋) (_ : Interval 𝕋))) M (fun s y i hi hs => Taylm.aux_inRange_plus hs
          (Taylm.aux_inRange_timesZeroInf (hw'.2 (i + 1) (by omega)) (hb.2 (M - (i + 1))
              (by omega))))
        (Taylm.aux_inRange_zero (𝕋 := 𝕋))
      rw [zero_add] at this
      exact this
    refine ⟨hw', by simpa using hb', ha.snoc ?_⟩
    -- and `a_(M + 1)` from `b_M`
    rw [Taylm.aux_taylorCoeff_arcsin M]
    exact Taylm.aux_inRange_timesZeroInf (hb'.2 M (by omega)) (Taylm.aux_inRange_recip_nat (M + 1)
        (by omega))

private theorem Taylm.aux_coef_mem {p k N j : ℕ} {f : Taylm.TaylorFunction} {X : Interval 𝕋}
    (hd : Taylm.step_isDomain p f X N = true) (hj : j ≤ N) {x : ℝ}
    (hx : Taylm.IsInRange X x) : -- --- CONCL ---
    Taylm.IsInRange (((Taylm.taylorCoefRange p k f X N).getD []).getD j ⟨zero, zero⟩)
      (iteratedDeriv j f.real x / (j.factorial : ℝ)) := by -- --- PROOF ---
  simp only [Taylm.taylorCoefRange, hd, Bool.not_true, Bool.false_eq_true, if_false,
    Option.getD_some]
  cases f with
  | tan => exact (Taylm.aux_hasCoeffs_tan hd hx N).2 j (by omega)
  | tanh => exact (Taylm.aux_hasCoeffs_tanh hd hx N).2 j (by omega)
  | asin => exact (Taylm.aux_hasCoeffs_asin hd hx N).2.2 j (by omega)
  -- `acos` is `asin` with the sign changed
  | acos =>
    obtain ⟨hI, hl, hc⟩ := Taylm.aux_hasCoeffs_asin (k := k) (N := N) hd hx N
    cases j with
    | zero =>
      simpa [Taylm.taylorCoefRange, Taylm.TaylorFunction.real] using Taylm.aux_inRange_rangeOf
        (Interval.acos_outer p k (⟨fun _ => X.inf, fun _ => X.sup⟩ : Interval (Vec 𝕋 1))) hx
    | succ i =>
      have h := Taylm.aux_inRange_neg (hc (i + 1) (by omega))
      have hi : i + 1 < (Taylm.step_asinCoef p k X N).length := by omega
      simp only [Taylm.TaylorFunction.real]
      rw [Taylm.aux_iteratedDeriv_arccos_succ i, neg_div]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at h
      simpa [Taylm.taylorCoefRange, List.getD_eq_getElem?_getD, List.getElem?_tail,
        List.getElem?_eq_getElem hi] using h
  | atan => exact Taylm.aux_inRange_atanCoef hj hx
  | sqrt => exact (Taylm.aux_inRange_sqrtCoef hd hj hx).2
  | _ => exact Taylm.aux_inRange_closedCoef hj (Taylm.aux_inRange_derivRange (by simp) hd hj hx)

omit [ToRat 𝕋] in
private theorem Taylm.aux_contDiffAt_real {p N m : ℕ} {f : Taylm.TaylorFunction} {X : Interval 𝕋}
    (hd : Taylm.step_isDomain p f X N = true) {x : ℝ} (hx : Taylm.IsInRange X x) : -- --- CONCL ---
    ContDiffAt ℝ m f.real x := by -- --- PROOF ---
  cases f with
  | tan => exact Real.contDiffAt_tan.mpr (Taylm.aux_inRange_tan hd hx).2
  | tanh => exact contDiff_tanh.contDiffAt
  | asin =>
    have := (Taylm.aux_hasCoeffs_asin (k := 0) hd hx N).1
    exact Real.contDiffAt_arcsin this.1.ne' this.2.ne
  | acos =>
    have := (Taylm.aux_hasCoeffs_asin (k := 0) (N := N) hd hx N).1
    exact Real.contDiffAt_arccos this.1.ne' this.2.ne
  | atan => exact Real.contDiff_arctan.contDiffAt
  | sqrt => exact Real.contDiffAt_sqrt (Taylm.aux_inRange_sqrtCoef hd (Nat.zero_le _) hx).1.ne'
  | sin => exact Real.contDiff_sin.contDiffAt
  | cos => exact Real.contDiff_cos.contDiffAt
  | exp => exact Real.contDiff_exp.contDiffAt
  | sinh => exact Real.contDiff_sinh.contDiffAt
  | cosh => exact Real.contDiff_cosh.contDiffAt
  -- `log` and the reciprocal leave out `0`
  | log =>
    simp only [Taylm.step_isDomain, Bool.and_eq_true] at hd
    have h0 := toReal_lt_of_ltStrict (by simpa using hd.1 : ltStrict zero X.inf = true)
    rw [toReal_zero] at h0
    exact Real.contDiffAt_log.mpr (h0.trans_le hx.1).ne'
  | inverse => exact contDiffAt_inv ℝ (Taylm.aux_ne_zero_of_isDomain hd hx)


-- =======================================  MAIN THEOREM  ======================================= --

theorem Taylm.taylorCoefRange_mem {p k N : ℕ} {f : Taylm.TaylorFunction} {X : Interval 𝕋}
    {x : ℝ} (hx : Taylm.IsInRange X x) : -- --- CONCL ---
    ∀ L ∈ Taylm.taylorCoefRange p k f X N, (∀ m : ℕ, ContDiffAt ℝ m f.real x) ∧
      ∀ j ≤ N, Taylm.IsInRange (L.getD j ⟨zero, zero⟩)
        (iteratedDeriv j f.real x / (j.factorial : ℝ)) := by -- --- PROOF ---
  intro L hL
  -- the certificate of the domain
  by_cases hd : Taylm.step_isDomain p f X N = true
  · have h := fun j hj => Taylm.aux_coef_mem (k := k) (j := j) hd hj hx
    simp only [Taylm.taylorCoefRange, hd, Bool.not_true, Bool.false_eq_true, if_false,
      Option.getD_some] at hL h
    obtain rfl := Option.some.inj hL
    exact ⟨fun _ => Taylm.aux_contDiffAt_real hd hx, h⟩
  · simp [Taylm.taylorCoefRange, hd] at hL

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
