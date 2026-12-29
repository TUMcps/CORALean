module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.ExpmNormInfFloat
public import CORALean.Global.Float.Instances.Real.Instances
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

@[expose] public section

/-!
# The bound of `expmNormInf` bounds how far the exponential moves

At `ℝ`, the number of `MatExp.expmNormInfBound` bounds every row sum of `|e^{Mt} - e^{Ct}|`, `M` in
the interval matrix and `C` its center, wherever the second number it returns is positive. The
same definition runs at floats, where the rounding errors are not covered.

## Inputs
* `inf` – lower bound of the interval matrix
* `sup` – upper bound
* `t` – time
* `M` – matrix

## Hypotheses
* `ht` – the time is nonnegative
* `hM` – `M` lies in the interval matrix
* `hpos` – `1 - rAS t / 2` is positive

## Conclusion
* every row sum of `|e^{Mt} - e^{Ct}|` is at most the bound
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open NormedSpace FloatOps SoundFloatArithmetic Matrix

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The norm is at most `r` where every row sum of absolute values is. -/
private theorem MatExp.aux_norm_le (X : Matrix (Fin n) (Fin n) ℝ) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, ∑ j, |X i j| ≤ r) : -- --- CONCL ---
    ‖X‖ ≤ r := by -- --- PROOF ---
  rw [Matrix.linfty_opNorm_def]
  have hsup : (Finset.univ.sup fun i : Fin n => ∑ j, ‖X i j‖₊) ≤ r.toNNReal := by
    refine Finset.sup_le fun i _ => ?_
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hr, NNReal.coe_sum]
    exact h i
  calc _ ≤ ((r.toNNReal : NNReal) : ℝ) := NNReal.coe_le_coe.mpr hsup
    _ = r := Real.coe_toNNReal r hr

/-- Every row sum is at most the norm. -/
private theorem MatExp.aux_row_le (X : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    ∑ j, |X i j| ≤ ‖X‖ := by
  rw [Matrix.linfty_opNorm_def]
  have h := NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun i : Fin n => ∑ j, ‖X i j‖₊) (Finset.mem_univ i))
  rwa [NNReal.coe_sum] at h

/-- The largest of the upward row sums: it is nonnegative, holds every row sum and stays below
every nonnegative bound of the rows. -/
private theorem MatExp.aux_largest (f : Fin n → Fin n → ℝ)
    (hf : ∀ i j, 0 ≤ f i j) : -- --- CONCL ---
    let m : ℝ := maximumOver (𝕋 := ℝ) fun i => sumUp fun j => f i j
    0 ≤ m ∧ (∀ i, ∑ j, f i j ≤ m) ∧
      ∀ b : ℝ, 0 ≤ b → (∀ i, ∑ j, f i j ≤ b) → m ≤ b := by -- --- PROOF ---
  intro m
  -- the upward sum and maximum are the sum and the maximum over the reals
  have hsum : ∀ {k : ℕ} (g : Fin k → ℝ), sumUp (𝕋 := ℝ) g = ∑ j, g j := by
    intro k g
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Fin.sum_univ_succ]
      exact congrArg (g 0 + ·) (ih _)
  have hmax : ∀ {k : ℕ} (g : Fin k → ℝ) (b : ℝ), 0 ≤ b → (∀ i, g i ≤ b) →
      maximumOver (𝕋 := ℝ) g ≤ b := by
    intro k
    induction k with
    | zero => intro g b hb _; exact hb
    | succ k ih =>
      intro g b hb h
      cases k with
      | zero => exact h 0
      | succ k =>
        change max (g 0) (maximumOver (𝕋 := ℝ) fun i => g i.succ) ≤ b
        exact max_le (h 0) (ih _ b hb fun i => h i.succ)
  -- every row sum is below the largest one
  have hrow : ∀ i, ∑ j, f i j ≤ m := fun i => by
    have h := le_maximumOver (𝕋 := ℝ) (fun i => sumUp fun j => f i j) i
    change sumUp (𝕋 := ℝ) (fun j => f i j) ≤ m at h
    rwa [hsum] at h
  refine ⟨?_, hrow, fun b hb h => hmax _ b hb fun i => by rw [hsum]; exact h i⟩
  by_cases hn : n = 0
  · subst hn; exact le_refl (0 : ℝ)
  · exact le_trans (Finset.sum_nonneg fun j _ => hf _ j) (hrow ⟨0, Nat.pos_of_ne_zero hn⟩)

/-- The powers of two matrices near each other differ by at most the recursion `d`. -/
private theorem MatExp.aux_pow_diff (M C : Matrix (Fin n) (Fin n) ℝ) {rA rS rAS : ℝ}
    (hA : ‖C‖ ≤ rA) (hS : ‖M - C‖ ≤ rS) (hAS : ‖M‖ ≤ rAS) (d : ℕ → ℝ) (hd0 : d 0 = 0)
    (hds : ∀ i, d (i + 1) = rAS * d i + rS * rA ^ i) (i : ℕ) : -- --- CONCL ---
    ‖M ^ i - C ^ i‖ ≤ d i := by -- --- PROOF ---
  have hrA : 0 ≤ rA := le_trans (norm_nonneg _) hA
  have hrS : 0 ≤ rS := le_trans (norm_nonneg _) hS
  have hrAS : 0 ≤ rAS := le_trans (norm_nonneg _) hAS
  -- the powers of the center
  have hpowC : ∀ i, ‖C ^ i‖ ≤ rA ^ i := fun i => by
    induction i with
    | zero =>
      refine MatExp.aux_norm_le _ (by positivity) fun k => ?_
      simp [Matrix.one_apply, apply_ite abs]
    | succ i ih =>
      rw [pow_succ, pow_succ]
      exact le_trans (norm_mul_le _ _) (mul_le_mul ih hA (norm_nonneg _) (pow_nonneg hrA _))
  -- `M^(i+1) - C^(i+1) = M (M^i - C^i) + (M - C) C^i`
  induction i with
  | zero => simp [hd0]
  | succ i ih =>
    have hsplit : M ^ (i + 1) - C ^ (i + 1) = M * (M ^ i - C ^ i) + (M - C) * C ^ i := by
      rw [pow_succ', pow_succ', mul_sub, sub_mul]
      abel
    rw [hsplit, hds]
    exact le_trans (norm_add_le _ _) (add_le_add
      (le_trans (norm_mul_le _ _) (mul_le_mul hAS ih (norm_nonneg _) hrAS))
      (le_trans (norm_mul_le _ _) (mul_le_mul hS (hpowC i) (norm_nonneg _) hrS)))

/-- The partial sums of a sequence with `e (i + 1) = b₂ e i + w b₁ ^ i`. -/
private theorem MatExp.aux_partial (e : ℕ → ℝ) {b₁ b₂ w : ℝ} (hb₁ : 0 ≤ b₁) (hb₁1 : b₁ < 1)
    (hb₂ : 0 ≤ b₂) (hb₂1 : b₂ < 1) (hw : 0 ≤ w) (he0 : e 0 = 0) (he : ∀ i, 0 ≤ e i)
    (hes : ∀ i, e (i + 1) = b₂ * e i + w * b₁ ^ i) (N : ℕ) : -- --- CONCL ---
    ∑ i ∈ Finset.range (N + 1), e i ≤ w / ((1 - b₁) * (1 - b₂)) := by -- --- PROOF ---
  have h1 : 0 < 1 - b₁ := by linarith
  have h2 : 0 < 1 - b₂ := by linarith
  have hgeo : ∑ i ∈ Finset.range N, b₁ ^ i ≤ (1 - b₁)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hb₁ hb₁1]
    exact (summable_geometric_of_lt_one hb₁ hb₁1).sum_le_tsum _ fun i _ => pow_nonneg hb₁ i
  -- the geometric series, and the recursion summed
  have hmono : ∑ i ∈ Finset.range N, e i ≤ ∑ i ∈ Finset.range (N + 1), e i := by
    rw [Finset.sum_range_succ]
    linarith [he N]
  have hrec : ∑ i ∈ Finset.range (N + 1), e i
      = b₂ * (∑ i ∈ Finset.range N, e i) + w * ∑ i ∈ Finset.range N, b₁ ^ i := by
    rw [Finset.sum_range_succ', he0, add_zero, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hes i
  have hmain : ∑ i ∈ Finset.range (N + 1), e i
      ≤ b₂ * (∑ i ∈ Finset.range (N + 1), e i) + w * (1 - b₁)⁻¹ := by
    conv_lhs => rw [hrec]
    exact add_le_add (mul_le_mul_of_nonneg_left hmono hb₂) (mul_le_mul_of_nonneg_left hgeo hw)
  -- solved for the sum
  rw [le_div_iff₀ (mul_pos h1 h2)]
  have hm := mul_le_mul_of_nonneg_right hmain h1.le
  have hinv : (b₂ * (∑ i ∈ Finset.range (N + 1), e i) + w * (1 - b₁)⁻¹) * (1 - b₁)
      = b₂ * (∑ i ∈ Finset.range (N + 1), e i) * (1 - b₁) + w := by
    rw [add_mul, mul_assoc w, inv_mul_cancel₀ h1.ne', mul_one]
  rw [hinv] at hm
  linarith [show (∑ i ∈ Finset.range (N + 1), e i) * ((1 - b₁) * (1 - b₂))
    = (∑ i ∈ Finset.range (N + 1), e i) * (1 - b₁)
      - b₂ * (∑ i ∈ Finset.range (N + 1), e i) * (1 - b₁) by ring]

/-- The difference of the two exponential series, below every majorant of its terms. -/
private theorem MatExp.aux_series (X Y : Matrix (Fin n) (Fin n) ℝ) (e : ℕ → ℝ) {c : ℝ}
    (hterm : ∀ i, ‖((i.factorial : ℝ)⁻¹) • (X ^ i - Y ^ i)‖ ≤ e i)
    (hpartial : ∀ N, ∑ i ∈ Finset.range N, e i ≤ c) : -- --- CONCL ---
    ‖exp X - exp Y‖ ≤ c := by -- --- PROOF ---
  have hseries : HasSum (fun i => ((i.factorial : ℝ)⁻¹) • (X ^ i - Y ^ i)) (exp X - exp Y) := by
    have h := (exp_series_hasSum_exp' (𝕂 := ℝ) X).sub (exp_series_hasSum_exp' (𝕂 := ℝ) Y)
    rw [show (fun i => ((i.factorial : ℝ)⁻¹) • (X ^ i - Y ^ i))
      = fun i => ((i.factorial : ℝ)⁻¹) • X ^ i - ((i.factorial : ℝ)⁻¹) • Y ^ i from
        funext fun i => smul_sub _ _ _]
    exact h
  rw [← hseries.tsum_eq]
  have hsumm : Summable fun i => ‖((i.factorial : ℝ)⁻¹) • (X ^ i - Y ^ i)‖ :=
    summable_of_sum_range_le (c := c) (fun i => norm_nonneg _) fun N =>
      le_trans (Finset.sum_le_sum fun i _ => hterm i) (hpartial N)
  refine le_trans (norm_tsum_le_tsum_norm hsumm) ?_
  exact Real.tsum_le_of_sum_range_le (fun i => norm_nonneg _) fun N =>
    le_trans (Finset.sum_le_sum fun i _ => hterm i) (hpartial N)

/-- The difference of the exponentials of two matrices near each other. -/
private theorem MatExp.aux_exp_diff (M C : Matrix (Fin n) (Fin n) ℝ) {rA rS rAS t : ℝ}
    (hA : ‖C‖ ≤ rA) (hS : ‖M - C‖ ≤ rS) (hAS : ‖M‖ ≤ rAS) (hle : rA ≤ rAS) (ht : 0 ≤ t)
    (hb : rAS * t / 2 < 1) : -- --- CONCL ---
    ‖exp (t • M) - exp (t • C)‖
      ≤ rS * t / ((1 - rA * t / 2) * (1 - rAS * t / 2)) := by -- --- PROOF ---
  have hrA : 0 ≤ rA := le_trans (norm_nonneg _) hA
  have hrS : 0 ≤ rS := le_trans (norm_nonneg _) hS
  have hrAS : 0 ≤ rAS := le_trans hrA hle
  have hb₁0 : 0 ≤ rA * t / 2 := by positivity
  have hb₂0 : 0 ≤ rAS * t / 2 := by positivity
  have hb₁1 : rA * t / 2 < 1 := lt_of_le_of_lt (by gcongr) hb
  -- the powers of the two matrices differ by at most `d i`
  set d : ℕ → ℝ := fun i => Nat.rec 0 (fun k x => rAS * x + rS * rA ^ k) i with hd
  have hd0 : d 0 = 0 := rfl
  have hds : ∀ i, d (i + 1) = rAS * d i + rS * rA ^ i := fun i => rfl
  have hd_nonneg : ∀ i, 0 ≤ d i := fun i => by
    induction i with
    | zero => exact le_of_eq hd0.symm
    | succ i ih => rw [hds]; positivity
  have hpow := MatExp.aux_pow_diff M C hA hS hAS d hd0 hds
  -- the majorant of the terms, `t ^ i d i / 2 ^ (i - 1)`
  set e : ℕ → ℝ := fun i => 2 * (t / 2) ^ i * d i with he
  have he0 : e 0 = 0 := by simp [he, hd0]
  have he_nonneg : ∀ i, 0 ≤ e i := fun i =>
    mul_nonneg (mul_nonneg zero_le_two (pow_nonneg (by positivity) _)) (hd_nonneg i)
  -- its recursion, and with it its partial sums
  have hes : ∀ i, e (i + 1) = rAS * t / 2 * e i + rS * t * (rA * t / 2) ^ i := fun i => by
    have hb1 : (rA * t / 2) ^ i = (t / 2) ^ i * rA ^ i := by
      rw [← mul_pow]; congr 1; ring
    simp only [he, hds, hb1, pow_succ]
    ring
  have hpartial : ∀ N, ∑ i ∈ Finset.range N, e i
      ≤ rS * t / ((1 - rA * t / 2) * (1 - rAS * t / 2)) := fun N => by
    refine le_trans ?_ (MatExp.aux_partial e hb₁0 hb₁1 hb₂0 hb (mul_nonneg hrS ht) he0
      he_nonneg hes N)
    rw [Finset.sum_range_succ]
    linarith [he_nonneg N]
  -- every term of the series of the difference lies below it, as `2^(i-1) ≤ i!`
  refine MatExp.aux_series _ _ e (fun i => ?_) hpartial
  rw [smul_pow, smul_pow, ← smul_sub, smul_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left (hpow i) (by positivity)) ?_
  cases i with
  -- the term of order zero vanishes
  | zero => simp [hd0, he0]
  | succ i =>
    have hfac : (2 : ℝ) ^ i ≤ ((i + 1).factorial : ℝ) := by
      have h := Nat.factorial_mul_pow_le_factorial (m := 1) (n := i)
      rw [Nat.factorial_one, one_mul, Nat.add_comm 1 i] at h
      exact_mod_cast h
    have hcoef : (((i + 1).factorial : ℝ)⁻¹) * t ^ (i + 1) ≤ 2 * (t / 2) ^ (i + 1) := by
      have hrew : 2 * (t / 2) ^ (i + 1) = ((2 : ℝ) ^ i)⁻¹ * t ^ (i + 1) := by
        rw [div_pow, pow_succ 2 i]
        field_simp
      rw [hrew]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hfac) (pow_nonneg ht _)
    exact mul_le_mul_of_nonneg_right hcoef (hd_nonneg (i + 1))


-- =======================================  MAIN THEOREM  ======================================= --

theorem MatExp.expmNormInfBound_le (inf sup : Fin n → Fin n → ℝ) {t : ℝ} (ht : 0 ≤ t)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : ∀ i j, inf i j ≤ M i j ∧ M i j ≤ sup i j)
    (hpos : 0 < (MatExp.expmNormInfBound (𝕋 := ℝ) inf sup t).2) : -- --- CONCL ---
    let C : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (inf i j + sup i j) / 2
    ∀ i, ∑ j, |(exp (t • M) - exp (t • C)) i j|
      ≤ (MatExp.expmNormInfBound (𝕋 := ℝ) inf sup t).1 := by -- --- PROOF ---
  intro C i
  -- the center and the radius that run, over the reals
  set Cf : Fin n → Fin n → ℝ := fun i j => (inf i j + sup i j) * (1 / (1 + 1)) with hCf
  set S : Fin n → Fin n → ℝ := fun i j => (sup i j - inf i j) * (1 / (1 + 1)) with hS
  have hCC : ∀ i j, C i j = Cf i j := fun i j => by
    simp only [C, Matrix.of_apply, hCf]; ring
  have hS0 : ∀ i j, 0 ≤ S i j := fun i j => by
    have := le_trans (hM i j).1 (hM i j).2
    simp only [hS]
    linarith
  have hD : ∀ i j, |M i j - C i j| ≤ S i j := fun i j => by
    have h := hM i j
    rw [abs_le, hCC]
    simp only [hCf, hS]
    constructor <;> linarith [h.1, h.2]
  -- the three norms that run
  obtain ⟨hrA0, hrA, hrAle⟩ := MatExp.aux_largest (fun i j => |Cf i j|) fun _ _ => abs_nonneg _
  obtain ⟨hrS0, hrS, -⟩ := MatExp.aux_largest (fun i j => |S i j|) fun _ _ => abs_nonneg _
  obtain ⟨hrAS0, hrAS, -⟩ := MatExp.aux_largest (fun i j => |Cf i j| + S i j)
    fun i j => add_nonneg (abs_nonneg _) (hS0 i j)
  set rA : ℝ := maximumOver (𝕋 := ℝ) fun i => sumUp fun j => |Cf i j| with hrAdef
  set rS : ℝ := maximumOver (𝕋 := ℝ) fun i => sumUp fun j => |S i j| with hrSdef
  set rAS : ℝ := maximumOver (𝕋 := ℝ) fun i => sumUp fun j => |Cf i j| + S i j with hrASdef
  have hle : rA ≤ rAS := hrAle rAS hrAS0 fun i =>
    le_trans (Finset.sum_le_sum fun j _ => le_add_of_nonneg_right (hS0 i j)) (hrAS i)
  -- the two numbers that run
  have h2 : (MatExp.expmNormInfBound (𝕋 := ℝ) inf sup t).2 = 1 - rAS * t / (1 + 1) := rfl
  have h1 : (MatExp.expmNormInfBound (𝕋 := ℝ) inf sup t).1
      = rA * rS * (t * t) / (1 + 1)
          / (rA * rAS * (t * t) / ((1 + 1) * (1 + 1)) - (rA + rAS) * t / (1 + 1) + 1)
        + rS * t / (1 - rAS * t / (1 + 1)) := rfl
  rw [h2] at hpos
  have hb : rAS * t / 2 < 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num]
    linarith
  have hb1 : rA * t / 2 < 1 := lt_of_le_of_lt (by gcongr) hb
  -- the norms of the three matrices
  have nC : ‖C‖ ≤ rA := MatExp.aux_norm_le _ hrA0 fun i => by
    simp only [hCC]; exact hrA i
  have nD : ‖M - C‖ ≤ rS := MatExp.aux_norm_le _ hrS0 fun i =>
    le_trans (Finset.sum_le_sum fun j _ => by
      rw [Matrix.sub_apply]; exact le_trans (hD i j) (le_abs_self _)) (hrS i)
  have nM : ‖M‖ ≤ rAS := MatExp.aux_norm_le _ hrAS0 fun i =>
    le_trans (Finset.sum_le_sum fun j _ => by
      have h := abs_sub_abs_le_abs_sub (M i j) (C i j)
      have hd := hD i j
      rw [hCC] at h hd
      linarith) (hrAS i)
  -- a row sum is below the norm, and the bound of the norm is the number that runs
  refine le_trans (MatExp.aux_row_le _ i)
    (le_trans (MatExp.aux_exp_diff M C nC nD nM hle ht hb) (le_of_eq ?_))
  rw [h1, show (1 : ℝ) + 1 = 2 by norm_num]
  have d1 : 1 - rA * t / 2 ≠ 0 := by linarith
  have d2 : 1 - rAS * t / 2 ≠ 0 := by linarith
  have hden : rA * rAS * (t * t) / (2 * 2) - (rA + rAS) * t / 2 + 1
      = (1 - rA * t / 2) * (1 - rAS * t / 2) := by ring
  rw [hden, div_add_div _ _ (mul_ne_zero d1 d2) d2,
    div_eq_div_iff (mul_ne_zero d1 d2) (mul_ne_zero (mul_ne_zero d1 d2) d2)]
  ring

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
