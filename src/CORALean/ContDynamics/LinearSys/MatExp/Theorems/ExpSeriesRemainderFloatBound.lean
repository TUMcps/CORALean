module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.ExpSeriesRemainderFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.AbsEntryLeNorm
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.NormExpSubExpTaylorLe
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.NormUpperBoundFloat
public import CORALean.ContSet.Interval.Real.Theorems.NormLeAbsMax

@[expose] public section

/-!
# The remainder bound holds every entry of the terms past the order

With `‖M‖ ≤ a` and `a < N + 2`, the tail of the series has norm at most
`a^(N+1) / (N+1)! / (1 - a / (N+2))`, and the rounded bound is above that.

## Inputs
* `A` – interval matrix
* `N` – order of the series

## Hypotheses
* none

## Conclusion
* every entry of `exp M` minus the series of `M` is within the bound
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open NormedSpace FloatOps SoundFloatArithmetic
open scoped Matrix.Norms.Operator

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem MatExp.abs_exp_sub_expTaylor_le_expSeriesRemainder (A : Interval (Mat 𝕋 n n))
    (N : ℕ) : -- --- CONCL ---
    ∀ r ∈ MatExp.expSeriesRemainder (MatExp.normUpperBound A) N,
      ∀ M : Mat ℝ n n, M ∈ A.toSet → ∀ i j,
        |exp M i j - Real.MatExp.expTaylor M N i j| ≤ toReal r := by -- --- PROOF ---
  intro r hr M hM i j
  set a := MatExp.normUpperBound A with ha
  -- the norm of `M` is below `a`, which is not negative
  have hMa : ‖M‖ ≤ toReal a :=
    (Real.Interval.norm_le_absMax hM).trans (MatExp.norm_absMax_le_normUpperBound A)
  have ha0 : 0 ≤ toReal a := (norm_nonneg M).trans hMa
  have hN : (0 : ℝ) < (N : ℝ) + 2 := by positivity
  unfold MatExp.expSeriesRemainder at hr
  dsimp only at hr
  split_ifs at hr with h
  swap
  · exact absurd hr (by simp)
  obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp hr
  rw [Bool.and_eq_true] at h
  set c : 𝕋 := nsmulDown (N + 2) one with hc
  set d := addDown one (neg (divUp a c)) with hddef
  have hpos : ∀ x : 𝕋, ltStrict zero x = true → 0 < toReal x := fun x hx => by
    have h := SoundFloatArithmetic.toReal_lt_of_ltStrict hx
    rwa [toReal_zero] at h
  -- the denominator: positive, and below the exact one
  have hd0 : 0 < toReal d := hpos _ h.2
  have hcount : ∀ k : ℕ, toReal (nsmulDown k (one : 𝕋)) ≤ k := fun k => by
    have h := nsmulDown_le k (one : 𝕋)
    rw [toReal_one] at h
    simpa using h
  have hdle : toReal d ≤ 1 - toReal a / ((N : ℝ) + 2) := by
    have hc0 : 0 < toReal c := hpos _ h.1
    have hcle : toReal c ≤ (N : ℝ) + 2 := by exact_mod_cast hcount (N + 2)
    have hq : toReal a / ((N : ℝ) + 2) ≤ toReal (divUp a c) :=
      (div_le_div_of_nonneg_left ha0 hc0 hcle).trans (div_le_divUp a c hc0)
    have hadd := addDown_le_add (one : 𝕋) (neg (divUp a c))
    rw [toReal_one, toReal_neg] at hadd
    linarith
  -- the numerator is above the exact one
  have hnum : ∀ k, ∀ g ∈ MatExp.step_powerOverFactorial a k,
      toReal a ^ k / (Nat.factorial k : ℝ) ≤ toReal g := by
    intro k
    induction k with
    | zero =>
      intro g hg
      obtain rfl := Option.mem_some.mp hg
      simp [toReal_one]
    -- one factor `a / (k + 1)` more, rounded up
    | succ k ih =>
      intro g hg
      obtain ⟨p, hp, hg⟩ := Option.bind_eq_some_iff.mp hg
      dsimp only at hg
      split_ifs at hg with hk
      obtain rfl := Option.some.inj hg
      have hk0 : 0 < toReal (nsmulDown (k + 1) (one : 𝕋)) := hpos _ hk
      have hkle : toReal (nsmulDown (k + 1) (one : 𝕋)) ≤ (k : ℝ) + 1 := by
        exact_mod_cast hcount (k + 1)
      have hq : toReal a / ((k : ℝ) + 1) ≤ toReal (divUp a (nsmulDown (k + 1) one)) :=
        (div_le_div_of_nonneg_left ha0 hk0 hkle).trans (div_le_divUp _ _ hk0)
      have hstep : toReal a ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)
          = toReal a ^ k / (Nat.factorial k : ℝ) * (toReal a / ((k : ℝ) + 1)) := by
        rw [Nat.factorial_succ, pow_succ]
        push_cast
        field_simp
      rw [hstep]
      have hn0 : 0 ≤ toReal a ^ k / (Nat.factorial k : ℝ) := by positivity
      exact (mul_le_mul (ih p hp) hq (by positivity) (hn0.trans (ih p hp))).trans
        (mul_le_mulUp _ _)
  -- the real tail bound at `M`, below the rounded one at `a`
  have hfrac : ‖M‖ / ((N : ℝ) + 2) ≤ toReal a / ((N : ℝ) + 2) := by gcongr
  have hlt : toReal a / ((N : ℝ) + 2) < 1 := by linarith
  have htail := Real.norm_exp_sub_expTaylor_le M N (lt_of_le_of_lt hfrac hlt)
  refine (Real.abs_entry_le_norm (exp M - Real.MatExp.expTaylor M N) i j).trans (htail.trans ?_)
  have hn := hnum (N + 1) f hf
  have hf0 : 0 ≤ toReal f := (div_nonneg (pow_nonneg ha0 _) (by positivity)).trans hn
  refine le_trans ?_ (le_trans (div_le_div₀ hf0 hn hd0 hdle) (div_le_divUp _ _ hd0))
  show ‖M‖ ^ (N + 1) / (Nat.factorial (N + 1) : ℝ) * (1 - ‖M‖ / ((N : ℝ) + 2))⁻¹
      ≤ toReal a ^ (N + 1) / (Nat.factorial (N + 1) : ℝ) / (1 - toReal a / ((N : ℝ) + 2))
  rw [div_eq_mul_inv (toReal a ^ (N + 1) / _)]
  refine mul_le_mul (by gcongr) (inv_anti₀ (by linarith) (by linarith))
    (inv_nonneg.mpr (by linarith)) (by positivity)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
