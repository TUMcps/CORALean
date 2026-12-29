module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.ExpMatZonoMixedFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.DependentTermsMatZonoFloatOuter
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.ExpIntervalMixedRestFloatMem
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.ExpTaylorTwo
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.InvFactorialBoundsFloat
public import CORALean.ContSet.Conversion.Float.Theorems.ZonotopeMatIntervalContains
public import CORALean.ContSet.Interval.Float.Theorems.Basic
public import CORALean.ContSet.Interval.Float.Theorems.MatMulOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.MatPlusOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.MatSmulOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.PowersOuter
public import CORALean.Global.Float.Instances.Real.Instances
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

@[expose] public section

/-!
# The split series of `expmMixed` encloses the exponential of every matrix of the set

At `ℝ`, the two sets of `MatExp.expMatZonoMixed` hold the series of every matrix `A` of the matrix
zonotope up to the order `k` and the rest of it, so `e^A` lies in their sum. The same definition
runs at floats, where the rounding errors are not covered.

## Inputs
* `C` – center
* `G` – generators
* `r` – step length
* `k` – order of the split
* `η` – order of the series
* `A` – matrix

## Hypotheses
* `hr` – the step is nonzero
* `hk` – the split is at least two
* `hkη` – the split is below the order
* `hA` – `A` lies in the matrix zonotope

## Conclusion
* the exponential of `A` lies in the sum of the two parts
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open NormedSpace FloatOps SoundFloatArithmetic
open scoped Pointwise

variable {n h : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A matrix zonotope over the reals with no error box holds the points of its exact part. -/
private theorem MatExp.aux_mem {l : ℕ} (c : Mat ℝ n n) (G : Fin l → Mat ℝ n n) {x : Mat ℝ n n}
    (hx : x ∈ (⟨l, c, G⟩ : CORALean.Real.Zonotope (Mat ℝ n n)).toSet) :
    x ∈ (⟨l, c, G, ⟨fun _ _ => zero, fun _ _ => zero⟩⟩ :
      Zonotope (Mat ℝ n n)).toSet := by
  refine ⟨x, hx, 0, ?_, add_zero x⟩
  exact fun _ => ⟨le_refl (0 : ℝ), le_refl (0 : ℝ)⟩

/-- The terms added one order after the other hold the terms of every matrix. -/
private theorem MatExp.aux_terms (M zSq : Zonotope (Mat ℝ n n)) {A : Mat ℝ n n}
    (hA : A ∈ M.toSet) (hSq : A * A ∈ zSq.toSet) (zH : Zonotope (Mat ℝ n n))
    (hH : Real.MatExp.expTaylor A 2 ∈ zH.toSet) (m : ℕ) : -- --- CONCL ---
    Real.MatExp.expTaylor A (m + 2) ∈ ((List.range' 3 m).foldl (fun e i => Zonotope.matPlus e
      (Zonotope.matSmul (MatExp.invFactorialBounds i).inf (MatExp.invFactorialBounds i).sup
        (Zonotope.powers M zSq (i - 2)))) zH).toSet := by -- --- PROOF ---
  induction m with
  | zero => simpa using hH
  | succ m ih =>
    rw [List.range'_concat, one_mul, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hsplit : Real.MatExp.expTaylor A (m + 1 + 2)
        = Real.MatExp.expTaylor A (m + 2) + ((Nat.factorial (3 + m) : ℝ)⁻¹) • A ^ (3 + m) := by
      unfold Real.MatExp.expTaylor
      rw [show m + 1 + 2 + 1 = m + 2 + 1 + 1 by omega, Finset.sum_range_succ,
        show m + 2 + 1 = 3 + m by omega]
    rw [hsplit]
    refine Zonotope.matPlus_outer _ _ (Set.add_mem_add ih ?_)
    have hpow : A ^ (3 + m) ∈ (Zonotope.powers M zSq (3 + m - 2)).toSet := by
      have h := Zonotope.powers_outer M zSq hA hSq (3 + m - 2)
      rwa [← pow_two, ← pow_add, show 2 + (3 + m - 2) = 3 + m by omega] at h
    exact Zonotope.matSmul_outer (MatExp.invFactorialBounds_mem (3 + m)).1
      (MatExp.invFactorialBounds_mem (3 + m)).2 _ hpow


-- =======================================  MAIN THEOREM  ======================================= --

theorem MatExp.expMatZonoMixed_outer (C : Mat ℝ n n) (G : Fin h → Mat ℝ n n) {r : ℝ} (hr : r ≠ 0)
    {k η : ℕ} (hk : 2 ≤ k) (hkη : k < η) {A : Mat ℝ n n}
    (hA : A ∈ (⟨h, C, G⟩ : CORALean.Real.Zonotope (Mat ℝ n n)).toSet) : -- --- CONCL ---
    ∀ E ∈ MatExp.expMatZonoMixed (𝕋 := ℝ) C G r k η,
      exp A ∈ E.1.toSet + E.2.toSet := by -- --- PROOF ---
  intro E hE
  obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp hE
  have hM := MatExp.aux_mem C G hA
  -- the matrix divided by the step lies in the set divided by the step
  have hs : divUp (one : ℝ) r = r⁻¹ := one_div r
  have hA' : r⁻¹ • A ∈ (⟨h, fun i j => mulUp (C i j) (divUp one r),
      fun g i j => mulUp (G g i j) (divUp one r)⟩ :
        CORALean.Real.Zonotope (Mat ℝ n n)).toSet := by
    obtain ⟨β, hβ, rfl⟩ := hA
    refine ⟨β, hβ, ?_⟩
    ext i j
    have hsum : (∑ g, β g • (fun a b => G g a b * divUp (one : ℝ) r : Mat ℝ n n)) i j
        = ∑ g, β g * (G g i j * r⁻¹) := by
      show (∑ g, β g • Matrix.of fun a b => G g a b * divUp (one : ℝ) r) i j = _
      rw [Matrix.sum_apply]
      exact Finset.sum_congr rfl fun g _ => by rw [hs]; rfl
    change r⁻¹ * (C + ∑ g, β g • G g) i j = C i j * divUp (one : ℝ) r
      + (∑ g, β g • (fun a b => G g a b * divUp (one : ℝ) r : Mat ℝ n n)) i j
    rw [hsum, hs, Matrix.add_apply, Matrix.sum_apply, mul_add, Finset.mul_sum, mul_comm r⁻¹]
    refine congrArg _ (Finset.sum_congr rfl fun g _ => ?_)
    rw [Matrix.smul_apply, smul_eq_mul]
    ring
  -- the dependent terms of the scaled set hold `A²` and the Taylor sum of order two
  have hdep := CORALean.MatExp.dependentTermsMatZonoFloat_outer ⟨h, _, _⟩ r hA'
  have hSq : A * A = r ^ 2 • ((r⁻¹ • A) * (r⁻¹ • A)) := by
    rw [smul_mul_smul_comm, smul_smul]
    have : r ^ 2 * (r⁻¹ * r⁻¹) = 1 := by field_simp
    rw [this, one_smul]
  have hH : 1 + Real.MatExp.expW (r⁻¹ • A) r = Real.MatExp.expTaylor A 2 := by
    rw [← Real.MatExp.expTaylor_two, smul_smul, mul_inv_cancel₀ hr, one_smul]
  have hsq := hdep.1
  rw [← hSq] at hsq
  have hsum := hdep.2
  rw [hH] at hsum
  -- the two parts
  have hfirst := MatExp.aux_terms _ _ hM (MatExp.aux_mem _ _ hsq) _
    (MatExp.aux_mem _ _ hsum) (k - 2)
  rw [show k - 2 + 2 = k by omega] at hfirst
  have hbox := Zonotope.matInterval_contains _ hM
  -- the power of order `k` lies in the last power, the next one in the product of the boxes
  have hk' := Zonotope.powers_outer _ _ hM (MatExp.aux_mem _ _ hsq) (k - 2)
  rw [← pow_two, ← pow_add, show 2 + (k - 2) = k by omega] at hk'
  have hpow := Interval.matMul_outer _ _ hbox (Zonotope.matInterval_contains _ hk')
  rw [← pow_succ'] at hpow
  have hrest := MatExp.mem_expIntervalMixedRest _ _ hkη hbox
    (by rw [Interval.materialiseMat_eq]; exact hpow) R hR
  exact ⟨_, hfirst, _, hrest, add_sub_cancel _ _⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
