module

public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.NormUpperBoundFloat
public import CORALean.ContDynamics.LinParamSys.Operations.InitReachInputDependenceFloat
public import CORALean.ContDynamics.LinParamSys.Theorems.ExtendedStepOuter
public import CORALean.ContDynamics.LinParamSys.Theorems.MemExtendFloat
public import CORALean.ContDynamics.LinParamSys.Theorems.StepSeriesFloatEncloses
public import CORALean.ContSet.Interval.Real.Theorems.NormLeAbsMax
public import CORALean.ContSet.Zonotope.Float.Theorems.RecenterSubMem
public import CORALean.ContSet.Zonotope.Float.Theorems.RecenterZeroMem

@[expose] public section

/-!
# The first step under an input that depends on the parameters of the matrix holds every run

With the state `(x, 1)` the run of `x' = A(p) x + u(p) + v(t)` is one of the matrix `[A(p) u(p) +
v₀; 0 0]`, `v₀` the center of the inputs, under `(v - v₀, 0)`. So `A(p)` and `u(p)` share the
factors of `p`, and the input set holds the origin.

## Inputs
* `A` – matrix zonotope
* `uc` – center of the constant input
* `uG` – its generators, one for each generator of `A`
* `V` – set of the inputs
* `R` – start set
* `r` – step
* `k` – intermediate order
* `η` – Taylor order
* `ρ` – zonotope order

## Hypotheses
* none

## Conclusion
* every run at one parameter `p` lies over the step in the first set and at its end in the second
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic NormedSpace ContSet ContSetLike
open MeasureTheory
open scoped Pointwise Matrix

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

omit [ToRat 𝕋] in
/-- The matrix `[A(p) u(p) + v₀]` lies in the joined set. -/
private theorem aux_join (A : Zonotope (Mat 𝕋 n n)) (uc v₀ : Vec 𝕋 n) (uG : Fin A.h → Vec 𝕋 n)
    {β : Fin A.h → ℝ} (hβ : ∀ i, |β i| ≤ 1) {E₀ : Mat ℝ n n}
    (hE : E₀ ∈ A.I_error.toSet) : -- --- CONCL ---
    let join : Mat 𝕋 n n → Vec 𝕋 n → Mat 𝕋 n (n + 1) := fun M v i =>
      Fin.append (M i) fun _ : Fin 1 => v i
    (fun i => Fin.append ((toRealMat A.c + ∑ k, β k • toRealMat (A.G k) + E₀ : Mat ℝ n n) i)
        fun _ : Fin 1 => (toRealVec uc + ∑ k, β k • toRealVec (uG k) + toRealVec v₀) i
      : Mat ℝ n (n + 1))
      ∈ (Zonotope.ofEntryBoundsMat (join A.c fun i => addDown (uc i) (v₀ i))
        (join A.c fun i => addUp (uc i) (v₀ i)) (fun i => join (A.G i) (uG i))
        (fun i => join (A.G i) (uG i)) ⟨join A.I_error.inf fun _ => zero,
          join A.I_error.sup fun _ => zero⟩).toSet := by -- --- PROOF ---
  intro join
  have hJ : ∀ (M : Mat 𝕋 n n) (v : Vec 𝕋 n) i j, toReal (join M v i (Fin.castAdd 1 j))
      = toReal (M i j) := fun M v i j => by simp only [join, Fin.append_left]
  have hJ' : ∀ (M : Mat 𝕋 n n) (v : Vec 𝕋 n) i (j : Fin 1), toReal (join M v i (Fin.natAdd n j))
      = toReal (v i) := fun M v i j => by simp only [join, Fin.append_right]
  set jr : Mat ℝ n n → Vec ℝ n → Mat ℝ n (n + 1) := fun M v i =>
    Fin.append (M i) fun _ : Fin 1 => v i with hjr
  have hR : ∀ (M : Mat ℝ n n) (v : Vec ℝ n) i j, jr M v i (Fin.castAdd 1 j) = M i j :=
    fun M v i j => by simp only [hjr, Fin.append_left]
  have hR' : ∀ (M : Mat ℝ n n) (v : Vec ℝ n) i (j : Fin 1), jr M v i (Fin.natAdd n j) = v i :=
    fun M v i j => by simp only [hjr, Fin.append_right]
  set q : Vec ℝ n := toRealVec uc + toRealVec v₀ with hq
  set lo : Vec 𝕋 n := fun i => addDown (uc i) (v₀ i) with hlo
  set hi : Vec 𝕋 n := fun i => addUp (uc i) (v₀ i) with hhi
  -- the joined center and generators lie between their bounds
  have h := Zonotope.ofEntryBoundsMat_outer (⟨A.h, jr (toRealMat A.c) q,
      fun k => jr (toRealMat (A.G k)) (toRealVec (uG k))⟩ : Real.Zonotope (Mat ℝ n (n + 1)))
    (⟨join A.I_error.inf fun _ => zero, join A.I_error.sup fun _ => zero⟩ :
      Interval (Mat 𝕋 n (n + 1)))
    (cLo := join A.c lo) (cHi := join A.c hi)
    (GLo := fun i => join (A.G i) (uG i)) (GHi := fun i => join (A.G i) (uG i))
    -- the center, whose last column is rounded both ways
    (fun i j => by
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · exact ⟨((hJ A.c lo i j).trans (hR (toRealMat A.c) q i j).symm).le,
          ((hR (toRealMat A.c) q i j).trans (hJ A.c hi i j).symm).le⟩
      · exact ⟨((hJ' A.c lo i j).le.trans (addDown_le_add _ _)).trans
            (hR' (toRealMat A.c) q i j).symm.le,
          (hR' (toRealMat A.c) q i j).le.trans
            ((add_le_addUp _ _).trans (hJ' A.c hi i j).symm.le)⟩)
    (fun k i j => by
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · have h := (hJ (A.G k) (uG k) i j).trans
          (hR (toRealMat (A.G k)) (toRealVec (uG k)) i j).symm
        exact ⟨h.le, h.ge⟩
      · have h := (hJ' (A.G k) (uG k) i j).trans
          (hR' (toRealMat (A.G k)) (toRealVec (uG k)) i j).symm
        exact ⟨h.le, h.ge⟩)
  -- the point at `β`, and the box joined with zeros
  refine h ⟨_, ⟨β, hβ, rfl⟩, jr E₀ 0, ?_, ?_⟩
  · refine Real.Interval.mem_mat_iff.mpr fun i j => ?_
    have he := Real.Interval.mem_mat_iff.mp hE
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · exact ⟨(hJ A.I_error.inf (fun _ => zero) i j).le.trans
          ((he i j).1.trans (hR E₀ 0 i j).symm.le),
        (hR E₀ 0 i j).le.trans ((he i j).2.trans (hJ A.I_error.sup (fun _ => zero) i j).symm.le)⟩
    · have h1 := ((hJ' A.I_error.inf (fun _ => zero) i j).trans toReal_zero).trans
        (hR' E₀ 0 i j).symm
      have h2 := ((hJ' A.I_error.sup (fun _ => zero) i j).trans toReal_zero).trans
        (hR' E₀ 0 i j).symm
      exact ⟨h1.le, h2.ge⟩
  -- the sum, column by column
  · funext i j
    show (jr (toRealMat A.c) q
      + ∑ k, β k • jr (toRealMat (A.G k)) (toRealVec (uG k)) + jr E₀ 0) i j = _
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, hR, Fin.append_left]
    · simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, hR', Fin.append_right,
        hq, Pi.zero_apply, add_zero, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
      ring


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinParamSys.initReachInputDependenceFloat_outer (A : Zonotope (Mat 𝕋 n n)) (uc : Vec 𝕋 n)
    (uG : Fin A.h → Vec 𝕋 n) (V R : Zonotope (Vec 𝕋 n)) (r : 𝕋) (k η ρ : ℕ) : -- --- CONCL ---
    ∀ Rs ∈ LinParamSys.initReachInputDependenceFloat A uc uG V R r k η ρ,
      -- the parameter `p = β`, with what the box of `A` adds
      ∀ {β : Fin A.h → ℝ} {E₀ : Mat ℝ n n} {x v : ℝ → Vec ℝ n},
        (∀ i, |β i| ≤ 1) → E₀ ∈ A.I_error.toSet → x 0 ∈ R.toSet →
        AEStronglyMeasurable v (volume.restrict (Set.Icc 0 (toReal r))) →
        (∀ t ∈ Set.Icc 0 (toReal r), v t ∈ V.toSet) → ContinuousOn x (Set.Icc 0 (toReal r)) →
        (∀ t ∈ Set.Icc 0 (toReal r), x t = x 0 + ∫ s in (0:ℝ)..t,
          ((toRealMat A.c + ∑ i, β i • toRealMat (A.G i) + E₀) *ᵥ x s
            + (toRealVec uc + ∑ i, β i • toRealVec (uG i)) + v s)) →
        (∀ t ∈ Set.Icc 0 (toReal r), x t ∈ Rs.1.toSet) ∧ x (toReal r) ∈ Rs.2.toSet
          := by -- --- PROOF ---
  intro Rs hRs β E₀ x v hβ hE hx0 hvm hvV hxc hx
  simp only [LinParamSys.initReachInputDependenceFloat, Option.mem_def, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hRs
  obtain ⟨S, hS, I, hI, rfl⟩ := hRs
  obtain ⟨hr, hEnc⟩ := LinParamSys.stepSeriesFloat_encloses _ r k η S hS
  -- 1. the extended matrix lies in the set of its series
  set M : Mat ℝ n n := toRealMat A.c + ∑ i, β i • toRealMat (A.G i) + E₀ with hM
  set q : Vec ℝ n := toRealVec uc + ∑ i, β i • toRealVec (uG i) + toRealVec V.c with hq
  set M' : Mat ℝ (n + 1) (n + 1) := Fin.append (fun i => Fin.append (M i) fun _ : Fin 1 => q i)
    (fun _ : Fin 1 => fun _ => 0) with hM'
  have hMem := LinParamSys.mem_extendMatFloat (aux_join A uc V.c uG hβ hE)
  rw [← Zonotope.materialiseMat_eq (LinParamSys.extendMatFloat _)] at hMem
  have hS' := hEnc M' hMem
  have hnorm := (Real.Interval.norm_le_absMax (Zonotope.matInterval_contains _ hMem)).trans
    (MatExp.norm_absMax_le_normUpperBound _)
  -- 2. the input around its center
  have hx' : ∀ t ∈ Set.Icc 0 (toReal r),
      x t = x 0 + ∫ s in (0:ℝ)..t, (M *ᵥ x s + q + (v s - toRealVec V.c)) := by
    intro t ht
    refine (hx t ht).trans (congrArg (x 0 + ·) (intervalIntegral.integral_congr fun s _ => ?_))
    show M *ᵥ x s + _ + v s = M *ᵥ x s + q + (v s - toRealVec V.c)
    rw [hq]
    abel
  obtain ⟨hover, a, ha, z, hz, hxr⟩ := hS'.extendedStep_outer hM' hr hnorm
    (Zonotope.zero_mem_recenter V) hx0 (hvm.sub aestronglyMeasurable_const)
    (fun t ht => Zonotope.sub_center_mem_recenter (hvV t ht)) hxc hx' I hI
  -- 3. the sums, reduced
  have hclose : ∀ {Y : Zonotope (Vec 𝕋 n)} {a z : Vec ℝ n}, a ∈ Y.toSet →
      z ∈ (I.project (Fin.castAdd 1)).toSet →
      a + z ∈ (Reduce.reduce (Plus.plus Y (I.project (Fin.castAdd 1))) ρ).toSet := fun ha hz =>
    Reduce.reduce_outer (Plus.plus _ (I.project (Fin.castAdd 1))) ρ
      (Plus.plus_outer (S := Zonotope (Vec 𝕋 n)) _ _ (Set.add_mem_add ha hz))
  refine ⟨fun t ht => ?_, ?_⟩
  · obtain ⟨a, ha, z, hz, hxt⟩ := hover t ht
    rw [hxt]
    exact hclose ha hz
  · rw [hxr]
    exact hclose ha hz

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
