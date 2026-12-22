module

public import CORALean.ContDynamics.LinearSys.Krylov.Operations.WindowErrorBoundFloat
public import CORALean.ContDynamics.LinearSys.Krylov.Operations.WindowErrorOkFloat
public import CORALean.ContDynamics.LinearSys.Krylov.Theorems.LyapunovCertificateFloatSound
public import CORALean.ContDynamics.LinearSys.Krylov.Theorems.RestartedBetaFloatSpec
public import CORALean.ContDynamics.LinearSys.Krylov.Theorems.RestartedErrorLeWeightedInside
public import CORALean.Global.Float.Sqrt

@[expose] public section

/-!
# The error bound inside a restart window is a bound

[1, Sec. 7] at every time of a window: with exact steps `v^{[j+1]} = e^{Δt_j A} v^{[j]}`,
approximate iterates `w^{[j+1]} = S_j w^{[j]}` from the same start, local 2-norm errors
`‖e^{Δt_j A} w^{[j]} - w^{[j+1]}‖₂ ≤ ε_j`, and in window `N` an approximate trajectory `W` with
`‖e^{sA} w^{[N]} - W(s)‖₂ ≤ ε_N` for every `s` of the window, the float
`Krylov.windowErrorBoundFloat` of an accepted weight bounds `‖e^{sA} v^{[N]} - W(s)‖₂` at every
such `s`. The floats are above the real recursion (`Krylov.restartedBetaFloat_spec`), the float
`e^{μ⁺Δt_N}` is above `e^{μs}` (its range is tested by `Krylov.windowErrorOkFloat`) and
`Krylov.restarted_error_le_weighted_inside` applies; `1/√a` is below the root of `1/a` rounded up.

## Inputs
* `p` – Newton steps per root
* `q` – squarings of the exponential
* `A` – matrix
* `P` – symmetric weight
* `L` – factor of `P - aI`
* `a` – shift
* `σ` – growth
* `Δt` – lengths of the windows
* `ε` – local 2-norm errors of the windows
* `N` – number of finished windows
* `T` – length of window `N`
* `v` – exact iterates
* `w` – approximate iterates
* `S` – approximate step maps
* `W` – approximate trajectory inside window `N`

## Hypotheses
* `hok` – the weight was accepted, a squaring is made, every window is nonnegative and in range
* `hT` – window `N` is no longer than `Δt N`
* `hv` – exact iterates follow the exact steps
* `hw` – approximate iterates follow the approximate steps
* `h0` – both start at the same vector
* `hloc` – local errors of the finished windows within the bounds
* `hin` – local error of window `N` within `ε_N` at every time of it

## Conclusion
* at every time of window `N` the 2-norm error is at most the float bound

## References

* [1] [T. Jawecki, W. Auzinger and O. Koch. "Computable upper error bounds for Krylov approximations
      to matrix exponentials and associated φ-functions". BIT Numerical Mathematics,
      2020.](../../../../../../references/2020/jawecki-bit-krylov-error-bounds.md)
-/

-- Authors:       Claude Sonnet 5.5
-- Written:       12-November-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic Matrix NormedSpace

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

/-- `‖e^{sA} v^{[N]} - W(s)‖₂ ≤ windowErrorBoundFloat` for `0 ≤ s ≤ T`, for an accepted weight. -/
theorem Krylov.windowErrorBoundFloat_sound (p q : ℕ) (A P L : Mat 𝕋 n n) (a σ : 𝕋)
    (Δt ε : ℕ → 𝕋) (N : ℕ) (T : ℝ)
    (hok : Krylov.windowErrorOkFloat q (Krylov.lyapunovCertificateFloat A P L a σ) Δt N = true)
    (hT : T ≤ toReal (Δt N))
    (v w : ℕ → Vec ℝ n) (S : ℕ → Vec ℝ n → Vec ℝ n) (W : ℝ → Vec ℝ n)
    (hv : ∀ j < N, v (j + 1) = exp (toReal (Δt j) • toRealMat A) *ᵥ v j)
    (hw : ∀ j < N, w (j + 1) = S j (w j)) (h0 : v 0 = w 0)
    (hloc : ∀ j < N,
      ‖exp (toReal (Δt j) • toRealMat A) *ᵥ w j - S j (w j)‖₂ ≤ toReal (ε j))
    (hin : ∀ s, 0 ≤ s → s ≤ T →
      ‖exp (s • toRealMat A) *ᵥ w N - W s‖₂ ≤ toReal (ε N)) : -- --- CONCL ---
    ∀ s, 0 ≤ s → s ≤ T → ‖exp (s • toRealMat A) *ᵥ v N - W s‖₂ ≤
      toReal (Krylov.windowErrorBoundFloat p q (Krylov.lyapunovCertificateFloat A P L a σ) Δt ε
        N) := by -- --- PROOF ---
  intro s hs0 hsT
  set c := Krylov.lyapunovCertificateFloat A P L a σ with hc
  unfold Krylov.windowErrorOkFloat at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨hok, hΔN⟩, hcap⟩ := hok
  have hΔN' : 0 ≤ toReal (Δt N) := by
    have := toReal_le_of_le hΔN
    rwa [toReal_zero] at this
  have hcok : c.ok = true := by
    unfold Krylov.restartedErrorOkFloat at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    exact hok.1.1
  -- the growth over the window: `e^{μs} ≤ e^{μ⁺Δt_N} ≤ g`
  have hq : 1 ≤ q := by
    unfold Krylov.restartedErrorOkFloat at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    exact hok.1.2
  set g := expUp q (mulUp (maximum FloatOps.zero c.rate) (Δt N)) with hg
  have hγ : ∀ s, 0 ≤ s → s ≤ T → Real.exp (toReal c.rate * s) ≤ toReal g := by
    intro s h0 h1
    have hcapR : toReal (mulUp (maximum FloatOps.zero c.rate) (Δt N)) ≤ 2 ^ q / 2 := by
      have h1 := toReal_le_of_le hcap
      have h2 := nsmulDown_le (2 ^ (q - 1)) (FloatOps.one : 𝕋)
      rw [toReal_one, mul_one] at h2
      refine h1.trans (h2.trans (le_of_eq ?_))
      obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      simp [pow_succ]
    refine (Real.exp_le_exp.2 ?_).trans (le_expUp q _ hcapR)
    refine le_trans ?_ (mul_le_mulUp (maximum FloatOps.zero c.rate) (Δt N))
    rw [toReal_maximum, toReal_zero]
    exact (mul_le_mul_of_nonneg_right (le_max_right 0 _) h0).trans
      (mul_le_mul_of_nonneg_left (h1.trans hT) (le_max_left 0 _))
  -- the local errors are nonnegative, the float recursion is above the real one
  have hε0 : ∀ j < N, 0 ≤ toReal (ε j) := fun j hj => (norm₂_nonneg _).trans (hloc j hj)
  have hεN : 0 ≤ toReal (ε N) := (norm₂_nonneg _).trans (hin s hs0 hsT)
  obtain ⟨hΔt, hnn, hstep⟩ := Krylov.restartedBetaFloat_spec p q c Δt ε N _ rfl hok hε0
  obtain ⟨hS, ha0, hb0, ha, hb, hPA⟩ := Krylov.lyapunovCertificateFloat_sound A P L a σ hcok
  set root := sqrtUp p c.upper with hroot
  have hrootle : Real.sqrt (toReal c.upper) ≤ toReal root := le_sqrtUp p c.upper
  have hmain := Krylov.restarted_error_le_weighted_inside (toRealMat A) (toRealMat P)
    (toReal c.rate) (toReal c.lower) (toReal c.upper) (toReal g) hS hPA ha hb ha0 N
    (fun j => toReal (Δt j)) T hγ hΔt v w S W (fun j => toReal (ε j))
    (fun j => toReal (Krylov.restartedBetaFloat q root c.rate Δt ε j)) hv hw h0 hloc
    (by simp [Krylov.restartedBetaFloat, toReal_zero]) hstep
    (hnn N le_rfl) hin s hs0 hsT
  -- the float bound: `1/√a` below the root of `1/a` rounded up, `g β_N + √b ε_N` below its float
  refine hmain.trans ?_
  have hsa : 0 < Real.sqrt (toReal c.lower) := Real.sqrt_pos.2 ha0
  have hinv : (Real.sqrt (toReal c.lower))⁻¹ ≤ toReal (sqrtUp p (divUp FloatOps.one c.lower)) := by
    have h1 := div_le_divUp (FloatOps.one : 𝕋) c.lower ha0
    rw [toReal_one] at h1
    calc (Real.sqrt (toReal c.lower))⁻¹ = Real.sqrt (toReal c.lower)⁻¹ := (Real.sqrt_inv _).symm
      _ ≤ Real.sqrt (toReal (divUp FloatOps.one c.lower)) :=
        Real.sqrt_le_sqrt (by rw [← one_div]; exact h1)
      _ ≤ _ := le_sqrtUp p _
  -- the sum `g β_N + √b ε_N` is below its float
  set βN := Krylov.restartedBetaFloat q root c.rate Δt ε N with hβN
  have hg0 : 0 ≤ toReal g := (Real.exp_pos _).le.trans (hγ s hs0 hsT)
  have hsum : toReal g * toReal βN + Real.sqrt (toReal c.upper) * toReal (ε N) ≤
      toReal (addUp (mulUp g βN) (mulUp root (ε N))) := by
    have h1 := add_le_addUp (mulUp g βN) (mulUp root (ε N))
    have h0 := mul_le_mulUp g βN
    have h2 := mul_le_mulUp root (ε N)
    have h3 := mul_le_mul_of_nonneg_right hrootle hεN
    linarith
  have hsum0 : 0 ≤ toReal g * toReal βN + Real.sqrt (toReal c.upper) * toReal (ε N) :=
    add_nonneg (mul_nonneg hg0 (hnn N le_rfl)) (mul_nonneg (Real.sqrt_nonneg _) hεN)
  rw [div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_left hinv hsum0).trans
    ((mul_le_mul_of_nonneg_right hsum (by exact (inv_nonneg.2 hsa.le).trans hinv)).trans
      (mul_le_mulUp _ _))

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
