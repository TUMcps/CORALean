module

public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.ExpRemainderMatMono
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.ExpSubExpTaylorMemExpRemainderInterval
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.InvFactorialBoundsFloat
public import CORALean.ContDynamics.LinearSys.Theorems.ExpIntegralMulVec
public import CORALean.ContDynamics.LinearSys.Theorems.ExpRemainderMatLeExpRemainderSquaringFloat
public import CORALean.ContDynamics.LinearSys.Theorems.HalvingsFloatSpec
public import CORALean.ContSet.Conversion.Float.Theorems.IntervalZonotopeContains
public import CORALean.ContSet.Conversion.Float.Theorems.ZonotopeIntervalContains
public import CORALean.ContSet.Interval.Float.Theorems.Basic
public import CORALean.ContSet.Interval.Float.Theorems.IsCompact
public import CORALean.ContSet.Interval.Float.Theorems.MatMulOuter
public import CORALean.ContSet.Interval.Float.Theorems.MatPlusOuter
public import CORALean.ContSet.Interval.Float.Theorems.MatPowOuter
public import CORALean.ContSet.Interval.Float.Theorems.MemPoint
public import CORALean.ContSet.Interval.Float.Theorems.MtimesIntervalMatOuter
public import CORALean.ContSet.Interval.Float.Theorems.PlusOuter
public import CORALean.ContSet.Interval.Float.Theorems.PowHiLe
public import CORALean.ContSet.Interval.Float.Theorems.PowLoLe
public import CORALean.ContSet.Interval.Float.Theorems.SmulOuter
public import CORALean.ContSet.Interval.Float.Theorems.SumTermsMatOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.MtimesIntervalMatStoredOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.PlusOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.RecenterSubMem
public import CORALean.ContSet.Zonotope.Float.Theorems.SmulIntervalOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.SumTermsMem
public import CORALean.ContSet.Zonotope.Float.Theorems.ToSetPoint
public import CORALean.HybridDynamics.Operations.TrajectoryErrorFloat
public import CORALean.HybridDynamics.Theorems.AbstractionErrorDecomp

@[expose] public section

/-!
# The float `trajectoryError` encloses the error of the constant-derivative flow

The error at `t ∈ [tmin, tmax]`, `0 ≤ tmin`, from the start `x₀` is that of the solution `e^{At}x₀ +
Γ(t)u` of `ẋ = Ax + u` against the constant flow `x₀ + (Ax₀ + b)t` [1, Eq. 3], `b` the input of
`GuardMap.sdcInput` at `tc` and the center of `R₀`, where the first moves on by `t f₁` and the
second by `t f₂`. For `x₀ ∈ R₀` it lies in the error set. Along the normal `ν` it is `c · x₀ − o`
for every start, with one `c` of the coefficient and one `o` of the offset: this is what `c_tilde`
and `d_tilde` hold, which CORA leaves undocumented. Both follow from `abstractionError_decomp` at
the constant input, the second from its difference to the start `0`.

## Inputs
* `sys` – float linear system
* `f₁` – first constant flow
* `f₂` – second constant flow
* `u` – constant input
* `R₀` – initial zonotope
* `tmin` – start of the time interval
* `tmax` – end of the time interval
* `tc` – expansion time
* `η` – Taylor order less one
* `ν` – normal vector of the halfspace
* `t` – time

## Hypotheses
* `hmin` – start time nonnegative
* `ht` – time within the interval

## Conclusion
* the errors lie in the error set and are affine in the start along the normal

## References

* [1] [M. Althoff and B. H. Krogh. "Avoiding Geometric Intersection Operations in Reachability
      Analysis of Hybrid Systems". Proceedings of the International Conference on Hybrid Systems:
      Computation and Control,
      2012.](../../../../references/2012/althoff-hscc-avoiding-intersection.md)
-/

-- Authors:       Claude Opus 5.5, Claude Opus 5.6
-- Written:       12-October-2026
-- Last update:   29-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float CORALean.Float.FloatOps CORALean.Float.SoundFloatArithmetic Matrix
open NormedSpace MeasureTheory

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- `(1/(m + 2)!) Aⁱ` lies in its bracket. -/
private theorem aux_term_mem (sys : LinearSys 𝕋 n) (i m : ℕ) :
    ((Nat.factorial (m + 2) : ℝ)⁻¹) • toRealMat sys.A ^ i
      ∈ (sys.step_trajectoryErrorTerm i m).toSet :=
  Interval.smul_outer (MatExp.invFactorialBounds_mem (m + 2)).1
    (MatExp.invFactorialBounds_mem (m + 2)).2 _
    (Interval.matPow_outer _ (Interval.mem_point sys.A) i)

/-- `tᵐ⁺¹ − tcᵐ⁺¹` lies between its bounds. -/
private theorem aux_power_mem {tmin tmax tc : 𝕋} (hmin : 0 ≤ toReal tmin) {t : ℝ}
    (ht : t ∈ Set.Icc (toReal tmin) (toReal tmax)) (m : ℕ) : -- --- CONCL ---
    toReal (LinearSys.step_trajectoryErrorPower tmin tmax tc m).1
        ≤ t ^ (m + 1) - toReal tc ^ (m + 1) ∧
      t ^ (m + 1) - toReal tc ^ (m + 1)
        ≤ toReal (LinearSys.step_trajectoryErrorPower tmin tmax tc m).2 := by -- --- PROOF ---
  have h1 := subDown_le_sub (powDown tmin (m + 1)) (Interval.powHi tc (m + 1))
  have h2 := sub_le_subUp (powUp tmax (m + 1)) (Interval.powLo tc (m + 1))
  have h3 := Interval.le_powHi tc (m + 1)
  have h4 := Interval.powLo_le tc (m + 1)
  have h5 := powDown_le hmin ht.1 (m + 1)
  have h6 := le_powUp (hmin.trans ht.1) ht.2 (m + 1)
  exact ⟨by simp only [LinearSys.step_trajectoryErrorPower]; linarith,
    by simp only [LinearSys.step_trajectoryErrorPower]; linarith⟩

/-- A vector as a column. -/
private def aux_col (x : Vec ℝ n) : Mat ℝ n 1 := fun i _ => x i

/-- A vector as a column of an interval matrix around it. -/
private theorem aux_col_mem {I : Interval (Vec 𝕋 n)} {x : Vec ℝ n} (hx : x ∈ I.toSet) :
    aux_col x ∈ (⟨fun i _ => I.inf i, fun i _ => I.sup i⟩ : Interval (Mat 𝕋 n 1)).toSet :=
  Interval.mem_mat_iff.mpr fun i _ => hx i

/-- `e^{tA} - 1 - tA` as the terms of the series from the square on and the remainder. -/
private theorem aux_exp_split (A : Mat ℝ n n) (t : ℝ) (k : ℕ) : -- --- CONCL ---
    exp (t • A) - 1 - t • A
      = (∑ m ∈ Finset.range k, t ^ (m + 2) • (((Nat.factorial (m + 2) : ℝ)⁻¹) • A ^ (m + 2)))
        + (exp (t • A) - Real.MatExp.expTaylor (t • A) (k + 1)) := by -- --- PROOF ---
  have h : Real.MatExp.expTaylor (t • A) (k + 1) = 1 + t • A
      + ∑ m ∈ Finset.range k, t ^ (m + 2) • (((Nat.factorial (m + 2) : ℝ)⁻¹) • A ^ (m + 2)) := by
    rw [Real.MatExp.expTaylor, Finset.sum_range_succ', Finset.sum_range_succ']
    have hs : ∀ m : ℕ, ((Nat.factorial (m + 1 + 1) : ℝ)⁻¹) • (t • A) ^ (m + 1 + 1)
        = t ^ (m + 2) • (((Nat.factorial (m + 2) : ℝ)⁻¹) • A ^ (m + 2)) := fun m => by
      rw [smul_pow, smul_comm]
    simp only [hs]
    simp only [zero_add, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_one,
      Nat.factorial_zero, pow_zero]
    abel
  rw [h]
  abel


-- =======================================  MAIN THEOREM  ======================================= --

/-- [1, Eq. 13] at floats, with the coefficient and the offset of the error along `ν`. -/
theorem LinearSys.trajectoryErrorFloat_outer (sys : LinearSys 𝕋 n) (f₁ f₂ u : Vec 𝕋 n)
    (R₀ : Zonotope (Vec 𝕋 n)) {tmin tmax tc : 𝕋} (hmin : 0 ≤ toReal tmin) (η : ℕ) (ν : Vec 𝕋 n)
    {t : ℝ} (ht : t ∈ Set.Icc (toReal tmin) (toReal tmax)) : -- --- CONCL ---
    let A := toRealMat sys.A
    let err := fun x₀ : Vec ℝ n =>
      (exp (t • A) *ᵥ x₀ + Real.MatExp.expIntegral A t *ᵥ toRealVec u + t • toRealVec f₁)
        - (GuardMap.sdcFlow A (GuardMap.sdcInput A (toRealVec u) (toReal tc) (η + 1)
            (toRealVec R₀.c)) x₀ t + t • toRealVec f₂)
    ∀ E ∈ sys.trajectoryErrorFloat f₁ f₂ u R₀ tmin tmax tc (η + 1) ν,
      (∀ x₀ ∈ R₀.toSet, err x₀ ∈ E.error.toSet) ∧
        ∃ c ∈ E.coefficient.toSet, ∃ o ∈ E.offset.toSet,
          ∀ x₀, toRealVec ν ⬝ᵥ err x₀ = c ⬝ᵥ x₀ - o 0 := by -- --- PROOF ---
  intro A err T hT
  have ht0 : 0 ≤ t := hmin.trans ht.1
  have htI : t ∈ Set.Icc 0 (toReal tmax) := ⟨ht0, ht.2⟩
  rw [Option.mem_def] at hT
  simp only [LinearSys.trajectoryErrorFloat, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at hT
  obtain ⟨s, hs, rfl⟩ := hT
  simp only [Interval.materialise_eq, Interval.materialiseMat_eq, Nat.add_sub_cancel]
  -- 1. every remainder on `[0, tmax]` lies in `E`
  have hW := LinearSys.expRemainderMat_le_expRemainderSquaringFloat sys (η + 1) s
    (LinearSys.halvingsFloat_spec (η := 16) (by norm_num) s hs)
  set W := sys.expRemainderSquaringFloat tmax (η + 1) s
  set Ê : Interval (Mat 𝕋 n n) := ⟨-W, W⟩ with hÊ
  have hWR : ∀ τ ∈ Set.Icc 0 (toReal tmax), ∀ j l,
      |(exp (τ • A) - Real.MatExp.expTaylor (τ • A) (η + 1)) j l| ≤ toReal (W j l) := by
    intro τ hτ j l
    have h := Real.MatExp.exp_sub_expTaylor_mem_expRemainderInterval A hτ.1 (η + 1) j l
    exact h.trans
      ((Real.MatExp.expRemainderMat_mono A hτ.1 hτ.2 (η + 1) j l).trans (hW j l))
  have hEmem : ∀ M : Mat ℝ n n, (∀ j l, |M j l| ≤ toReal (W j l)) → M ∈ Ê.toSet :=
    fun M hM => Interval.mem_mat_iff.mpr fun j l =>
      ⟨(toReal_neg (W j l)).le.trans (abs_le.mp (hM j l)).1, (abs_le.mp (hM j l)).2⟩
  -- 2. the decomposition of the error at the constant input
  set uR : Vec ℝ n := toRealVec u with huR
  set ρB := Interval.mtimesIntervalMat (Interval.smul tmax tmax Ê) (Interval.point u) with hρB
  have hS : ∀ M : Mat ℝ n n, (∀ j l, |M j l| ≤ (fun j l => toReal (W j l) : Mat ℝ n n) j l) →
      ∀ v ∈ ({uR} : Set (Vec ℝ n)), toReal tmax • (M *ᵥ v) ∈ ρB.toSet := fun M hM v hv => by
    rw [Set.mem_singleton_iff.mp hv, ← Matrix.smul_mulVec]
    exact Interval.mtimesIntervalMat_outer _ _ (Set.mem_biUnion
      (Interval.smul_outer le_rfl le_rfl _ (hEmem M hM)) ⟨uR, Interval.mem_point u, rfl⟩)
  have hS0 : (0 : Vec ℝ n) ∈ ρB.toSet := by
    simpa using hS 0 (fun j l => by simpa using (abs_nonneg _).trans (hWR 0 ⟨le_rfl, htI.1.trans
      htI.2⟩ j l)) uR rfl
  -- the error from any start, the inputs of the decomposition all being `u`
  have hdec : ∀ x₀ : Vec ℝ n, ∃ ρ ∈ ρB.toSet, err x₀
      = t • ((∑ m ∈ Finset.range η, (((Nat.factorial (m + 2) : ℝ)⁻¹) • A ^ (m + 2)) *ᵥ
            (t ^ (m + 1) • x₀ + (-(toReal tc ^ (m + 1))) • toRealVec R₀.c))
          + (∑ m ∈ Finset.range (η + 1), ((t ^ (m + 1) - toReal tc ^ (m + 1)) •
            (((Nat.factorial (m + 2) : ℝ)⁻¹) • A ^ (m + 1))) *ᵥ uR)
          + (toRealVec f₁ - toRealVec f₂))
        + (exp (t • A) - Real.MatExp.expTaylor (t • A) (η + 1)) *ᵥ x₀ + ρ := by
    intro x₀
    obtain ⟨w, hw, ρ, hρ, hid⟩ := GuardMap.abstractionError_decomp A
      (convex_singleton uR) isClosed_singleton Bornology.isBounded_singleton
      (Set.singleton_nonempty uR) (Interval.convex_toSet ρB)
      (Interval.isCompact_toSet ρB).isClosed (Interval.isCompact_toSet ρB).isBounded hS0
      uR (toRealVec R₀.c) (toReal tc) htI (fun j l => toReal (W j l)) hWR hS x₀ (u := fun _ => uR)
      (fun _ _ => rfl) aestronglyMeasurable_const
    have hw' : ∀ i, w i = uR := hw
    -- `Γ(t)u` is the integral of the constant input
    have hint : Real.MatExp.expIntegral A t *ᵥ uR
        = ∫ s in (0:ℝ)..t, exp ((t - s) • A) *ᵥ uR := by
      rw [Real.MatExp.expIntegral_mulVec _ _ ht0]
      have h := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := t)
        (f := fun σ => exp (σ • A) *ᵥ uR) t
      simp only [sub_self, sub_zero] at h
      exact h.symm
    simp only [hw', sub_self, Matrix.mulVec_zero, Finset.sum_const_zero, add_zero] at hid
    refine ⟨ρ, hρ, ?_⟩
    simp only [err]
    rw [add_sub_add_comm, ← huR, hint, hid]
    module
  refine ⟨fun x₀ hx₀ => ?_, ?_⟩
  · -- 3. the error set, part by part
    obtain ⟨ρ, hρ, hid⟩ := hdec x₀
    rw [hid, add_assoc]
    refine Zonotope.plus_outer _ _ (Set.add_mem_add (Zonotope.smul_mem_smulInterval _ ht.1 ht.2
      (Zonotope.plus_outer _ _ (Set.add_mem_add (Zonotope.plus_outer _ _ (Set.add_mem_add
        (Zonotope.sum_mem_sumTerms _ _ _ fun m _ => ?_)
        (Zonotope.sum_mem_sumTerms _ _ _ fun m _ => ?_))) ?_)))
      (Interval.zonotope_contains _ (Interval.plus_outer _ _ (Set.add_mem_add
        (Interval.mtimesIntervalMat_outer _ _ (Set.mem_biUnion (hEmem _ (hWR t htI))
          ⟨x₀, Zonotope.interval_contains R₀ hx₀, rfl⟩)) hρ))))
    · -- `(Aᵐ⁺²/(m + 2)!)(tᵐ⁺¹(x₀ − ξ) + (tᵐ⁺¹ − tcᵐ⁺¹)ξ)`
      have heq : t ^ (m + 1) • x₀ + (-(toReal tc ^ (m + 1))) • toRealVec R₀.c
          = t ^ (m + 1) • (x₀ - toRealVec R₀.c)
            + (t ^ (m + 1) - toReal tc ^ (m + 1)) • toRealVec R₀.c := by module
      rw [heq]
      exact Zonotope.mtimesIntervalMatStored_outer _ _ (aux_term_mem sys _ m)
        (Zonotope.plus_outer _ _ (Set.add_mem_add
          (Zonotope.smul_mem_smulInterval _ (powDown_le hmin ht.1 _) (le_powUp ht0 ht.2 _)
            (Zonotope.sub_center_mem_recenter hx₀))
          (Zonotope.smul_mem_smulInterval _ (aux_power_mem hmin ht m).1
            (aux_power_mem hmin ht m).2 (by rw [Zonotope.toSet_point]; rfl))))
    · -- `(Aᵐ⁺¹/(m + 2)!)((tᵐ⁺¹ − tcᵐ⁺¹)u)`
      rw [Matrix.smul_mulVec, ← Matrix.mulVec_smul]
      exact Zonotope.mtimesIntervalMatStored_outer _ _ (aux_term_mem sys _ m)
        (Zonotope.smul_mem_smulInterval _ (aux_power_mem hmin ht m).1
          (aux_power_mem hmin ht m).2 (by rw [Zonotope.toSet_point]; rfl))
    · -- the flow correction
      rw [sub_eq_add_neg]
      refine Zonotope.plus_outer _ _ (Set.add_mem_add (by rw [Zonotope.toSet_point]; rfl) ?_)
      rw [Zonotope.toSet_point]
      exact (funext fun i => toReal_neg (f₂ i)).symm
  · -- 4. the coefficient and the offset: the error from `x₀` against that from `0`
    set N : Mat ℝ 1 n := fun _ j => toReal (ν j) with hN
    have hNmem : N ∈ (Interval.point fun _ j => ν j : Interval (Mat 𝕋 1 n)).toSet :=
      Interval.mem_mat_iff.mpr fun _ _ => ⟨le_rfl, le_rfl⟩
    obtain ⟨ρ, hρ, hid⟩ := hdec 0
    set D : Mat ℝ n n := exp (t • A) - 1 - t • A with hD
    refine ⟨fun j => (N * D : Mat ℝ 1 n) 0 j, fun j => ?_,
      fun _ => -(toRealVec ν ⬝ᵥ err 0), fun _ => ?_, fun x₀ => ?_⟩
    · -- the coefficient `ν'(e^{tA} − 1 − tA)`
      rw [hD, aux_exp_split A t η, Matrix.mul_add, Matrix.mul_sum]
      refine Interval.mem_mat_iff.mp (Interval.matPlus_outer _ _
        (Interval.sumTermsMat_outer fun m _ => ?_)
        (Interval.matMul_outer _ _ hNmem (hEmem _ (hWR t htI)))) 0 j
      rw [Matrix.mul_smul]
      exact Interval.smul_outer (powDown_le hmin ht.1 _) (le_powUp ht0 ht.2 _) _
        (Interval.matMul_outer _ _ hNmem (aux_term_mem sys _ m))
    · -- the offset
      have hcol : ∀ (x : Vec ℝ n), (N * aux_col x : Mat ℝ 1 1) 0 0
          = toRealVec ν ⬝ᵥ x := fun _ => rfl
      have hcol2 : ∀ (T : Mat ℝ n n) (x : Vec ℝ n),
          (N * T * aux_col x : Mat ℝ 1 1) 0 0 = toRealVec ν ⬝ᵥ T *ᵥ x :=
        fun T x => by rw [Matrix.mul_assoc]; rfl
      have hpt : ∀ x : Vec 𝕋 n, aux_col (toRealVec x)
          ∈ (Interval.point fun i _ => x i : Interval (Mat 𝕋 n 1)).toSet := fun x =>
        Interval.mem_mat_iff.mpr fun _ _ => ⟨le_rfl, le_rfl⟩
      -- the sum of the intervals holds the sum of the terms along `ν`
      have hoff := Interval.matPlus_outer _ _ (Interval.smul_outer ht.1 ht.2 _
        (Interval.matPlus_outer _ _ (Interval.matPlus_outer _ _
          (Interval.sumTermsMat_outer (N := η) fun m _ => Interval.smul_outer
            (c := -(toReal tc ^ (m + 1)))
            (by rw [toReal_neg]; exact neg_le_neg (Interval.le_powHi tc (m + 1)))
            (by rw [toReal_neg]; exact neg_le_neg (Interval.powLo_le tc (m + 1))) _
            (Interval.matMul_outer _ _ (Interval.matMul_outer _ _ hNmem
              (aux_term_mem sys (m + 2) m)) (hpt R₀.c)))
          (Interval.sumTermsMat_outer (N := η + 1) fun m _ => Interval.smul_outer
            (aux_power_mem (tc := tc) hmin ht m).1 (aux_power_mem (tc := tc) hmin ht m).2 _
            (Interval.matMul_outer _ _ (Interval.matMul_outer _ _ hNmem
              (aux_term_mem sys (m + 1) m)) (hpt u))))
          (Interval.matMul_outer _ _ hNmem (aux_col_mem (I := ⟨fun i => subDown (f₁ i) (f₂ i),
            fun i => subUp (f₁ i) (f₂ i)⟩) (x := toRealVec f₁ - toRealVec f₂) fun i =>
              ⟨subDown_le_sub (f₁ i) (f₂ i), sub_le_subUp (f₁ i) (f₂ i)⟩))))
        (Interval.matMul_outer _ _ hNmem (aux_col_mem hρ))
      have h00 := Interval.mem_mat_iff.mp hoff 0 0
      -- that sum is the error from the start `0`
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, hcol, hcol2,
        Matrix.smul_mulVec, dotProduct_smul] at h00
      have hval : toRealVec ν ⬝ᵥ err 0 = toRealVec ν ⬝ᵥ _ := congrArg _ hid
      simp only [smul_zero, zero_add, Matrix.mulVec_zero, add_zero, dotProduct_add,
        dotProduct_smul, dotProduct_sum, Matrix.mulVec_smul, Matrix.smul_mulVec] at hval
      rw [← hval] at h00
      exact ⟨(toReal_neg _).trans_le (neg_le_neg h00.2),
        (neg_le_neg h00.1).trans_eq (toReal_neg _).symm⟩
    · -- the error along `ν`
      have h : err x₀ = D *ᵥ x₀ + err 0 := by
        simp only [err, hD, GuardMap.sdcFlow, Matrix.sub_mulVec, Matrix.one_mulVec,
          Matrix.mulVec_zero, Matrix.smul_mulVec]
        module
      have h2 : (fun j => (N * D : Mat ℝ 1 n) 0 j : Vec ℝ n) ⬝ᵥ x₀
          = toRealVec ν ⬝ᵥ D *ᵥ x₀ := by
        rw [Matrix.dotProduct_mulVec]
        rfl
      rw [h, dotProduct_add, h2]
      ring

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
