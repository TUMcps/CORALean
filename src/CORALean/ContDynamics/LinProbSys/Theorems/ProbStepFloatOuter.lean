module

public import CORALean.ContDynamics.LinProbSys.Operations.ProbStepFloat
public import CORALean.ContDynamics.LinProbSys.Theorems.NoiseCovarianceAdd
public import CORALean.ContDynamics.LinProbSys.Theorems.NoiseCovarianceFloatMem
public import CORALean.ContDynamics.LinearSys.Operations.CanonicalFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.MulExpIntegralEq
public import CORALean.ContDynamics.LinearSys.Theorems.ExpIntegralConstInput
public import CORALean.ContDynamics.LinearSys.Theorems.NoiseCovariancePosSemidef
public import CORALean.ContDynamics.LinearSys.Theorems.ReachStandardSoundFloatOuter
public import CORALean.ContDynamics.LinearSys.Theorems.VerifyZonoToZonotopeContains
public import CORALean.ContSet.Interval.Float.Theorems.LoewnerUpperPosSemidef
public import CORALean.ContSet.Zonotope.Float.Theorems.AbsorbRoundingOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.Basic
public import CORALean.ContSet.Zonotope.Float.Theorems.PlusOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.ReduceGirardOuter
public import Mathlib.Algebra.QuadraticDiscriminant

@[expose] public section

/-!
# One float step of the laws holds the law of every run

From `N(μ, S₀)` with `μ` in the means and `S₀` below `S`, under any input of the set, the state at
the time `t` has the law `N(e^{At} μ + ∫ e^{A(t-s)} B u(s) ds, e^{At} S₀ e^{Aᵀt} + Σ_s(t))`. At the
end its mean lies in the means and its covariance below the covariance of the step, which is what
the next step asks. Within the step the support function of its confidence set
`{x | (x - mean)ᵀ cov⁻¹ (x - mean) ≤ γ²}` is at most that of the confidence set of the result, in
every direction `l`: so the one lies in the other.

## Inputs
* `A` – system matrix
* `Bm` – input matrix
* `C` – noise matrix
* `c` – center of the means
* `G` – generators of the means
* `S` – covariance at the start
* `γ` – size of the confidence sets
* `uc` – center of the inputs
* `GU` – generators of the inputs
* `cert` – Lyapunov certificate, if any
* `speed` – choice of the curvature
* `r` – step
* `ρ` – zonotope order
* `k` – number of halvings of the noise
* `η` – order of the series of the noise
* `p` – precision of the roots
* `b` – factors of the initial mean
* `S₀` – covariance of the initial law
* `u` – input signal

## Hypotheses
* `hγ` – size nonnegative
* `hr` – step nonnegative
* `hb` – factors between `-1` and `1`
* `hS₀` – the initial covariance is positive semidefinite
* `hS` – it is below `S`
* `hu` – the input stays in its set
* `hum` – the input is measurable

## Conclusion
* the law at the end is below the one of the result, and every confidence set of the step lies in
  that over the step
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Matrix NormedSpace CORALean.Float MeasureTheory ContSetLike
open SoundFloatArithmetic
open FloatOps (mulUp maximum)

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m mG mU q : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The noise covariance grows with the time: the difference is the one of `t - s` carried through
`s`. -/
private theorem aux_noise_mono (A : Mat ℝ n n) (C : Mat ℝ n m) {s t : ℝ}
    (hst : s ≤ t) : -- --- CONCL ---
    (noiseCovariance A C t - noiseCovariance A C s).PosSemidef := by -- --- PROOF ---
  have h := noiseCovariance_add A C s (t - s)
  rw [add_sub_cancel] at h
  rw [h, add_sub_cancel_right]
  have := (noiseCovariance_posSemidef A C (sub_nonneg.mpr hst)).mul_mul_conjTranspose_same
    (exp (s • A))
  rwa [conjTranspose_eq_transpose_of_trivial, ← Matrix.exp_transpose, transpose_smul] at this

/-- The Cauchy-Schwarz inequality of a positive semidefinite form. -/
private theorem aux_cauchy {S : Mat ℝ n n} (hS : S.PosSemidef) (x y : Vec ℝ n) : -- --- CONCL ---
    (x ⬝ᵥ S *ᵥ y) ^ 2 ≤ (x ⬝ᵥ S *ᵥ x) * (y ⬝ᵥ S *ᵥ y) := by -- --- PROOF ---
  have hsymm : y ⬝ᵥ S *ᵥ x = x ⬝ᵥ S *ᵥ y := by
    have hT : Sᵀ = S := by simpa [IsHermitian] using hS.isHermitian
    rw [dotProduct_mulVec, ← mulVec_transpose, hT, dotProduct_comm]
  -- the form at `x + τ y` is a quadratic polynomial without a sign change
  have hquad : ∀ τ : ℝ, 0 ≤ (y ⬝ᵥ S *ᵥ y) * (τ * τ) + (2 * (x ⬝ᵥ S *ᵥ y)) * τ
      + x ⬝ᵥ S *ᵥ x := fun τ => by
    have h := hS.dotProduct_mulVec_nonneg (x + τ • y)
    simp only [star_trivial, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, hsymm] at h
    linarith
  have := discrim_le_zero hquad
  rw [discrim] at this
  linarith

/-- The support of a confidence set moved by `F`, with a noise below that of the step, is at most
the support at the start with the noise of the step and a move `(F - 1) z`. -/
private theorem aux_confidence {S₀ S N Nr F : Mat ℝ n n} {γ : ℝ} (hγ : 0 ≤ γ)
    (hS₀ : S₀.PosSemidef) (hS : (S - (S₀ + Nr)).PosSemidef) (hN : N.PosSemidef)
    (hNr : (Nr - N).PosSemidef) (l : Vec ℝ n) : -- --- CONCL ---
    ∃ z : Vec ℝ n, (∀ i, |z i| ≤ γ * √(S₀ i i)) ∧
      γ * √(l ⬝ᵥ (F * S₀ * Fᵀ + N) *ᵥ l) ≤ l ⬝ᵥ (F - 1) *ᵥ z
        + γ * √(l ⬝ᵥ S *ᵥ l) := by -- --- PROOF ---
  set d : Vec ℝ n := (F - 1)ᵀ *ᵥ l with hd
  have hq : ∀ {M : Mat ℝ n n}, M.PosSemidef → ∀ x : Vec ℝ n, 0 ≤ x ⬝ᵥ M *ᵥ x := fun hM x => by
    simpa using hM.dotProduct_mulVec_nonneg x
  -- the forms `a`, `e`, `c`, `ν` of the start and the noise
  set a := l ⬝ᵥ S₀ *ᵥ l with ha
  set e := l ⬝ᵥ S₀ *ᵥ d with he
  set c := d ⬝ᵥ S₀ *ᵥ d with hc
  set ν := l ⬝ᵥ N *ᵥ l with hν
  have ha0 : 0 ≤ a := hq hS₀ l
  have hc0 : 0 ≤ c := hq hS₀ d
  have hν0 : 0 ≤ ν := hq hN l
  have hsymm : d ⬝ᵥ S₀ *ᵥ l = e := by
    have hT : S₀ᵀ = S₀ := by simpa [IsHermitian] using hS₀.isHermitian
    rw [he, dotProduct_mulVec, ← mulVec_transpose, hT, dotProduct_comm]
  -- the form of the moved covariance
  have hF : Fᵀ *ᵥ l = l + d := by
    rw [hd, transpose_sub, transpose_one, sub_mulVec, one_mulVec]
    abel
  have hmoved : l ⬝ᵥ (F * S₀ * Fᵀ + N) *ᵥ l = a + 2 * e + c + ν := by
    rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, hF, dotProduct_mulVec l F,
      ← mulVec_transpose, hF, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hsymm]
    ring
  -- the form of the result is at least that of the start with the noise
  have hbig : a + ν ≤ l ⬝ᵥ S *ᵥ l := by
    have h1 := hq hS l
    have h2 := hq hNr l
    simp only [sub_mulVec, add_mulVec, dotProduct_sub, dotProduct_add] at h1 h2
    linarith
  -- the triangle inequality of the roots
  have htri : √(a + 2 * e + c + ν) ≤ √(a + ν) + √c := by
    have hcs : e ≤ √a * √c := by
      rw [← Real.sqrt_mul ha0]
      exact Real.le_sqrt_of_sq_le (aux_cauchy hS₀ l d)
    have h1 : √a ≤ √(a + ν) := Real.sqrt_le_sqrt (by linarith)
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h2 := Real.sq_sqrt (add_nonneg ha0 hν0)
    have h3 := Real.sq_sqrt hc0
    nlinarith [mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg c)]
  -- the point of the confidence set in the direction `d`
  refine ⟨(γ / √c) • (S₀ *ᵥ d), fun i => ?_, ?_⟩
  · have hi := aux_cauchy hS₀ (Pi.single i 1) d
    simp only [single_one_dotProduct, mulVec_single_one, col_apply] at hi
    have h1 : |(S₀ *ᵥ d) i| ≤ √(S₀ i i) * √c := by
      rw [← Real.sqrt_mul' _ hc0]
      exact Real.abs_le_sqrt hi
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (by positivity)]
    -- the direction of length 0 gives the origin
    rcases (Real.sqrt_nonneg c).eq_or_lt with h0 | h0
    · rw [← h0, div_zero, zero_mul]
      positivity
    · calc γ / √c * |(S₀ *ᵥ d) i| ≤ γ / √c * (√(S₀ i i) * √c) := by gcongr
        _ = γ * √(S₀ i i) := by field_simp
  · have hdz : l ⬝ᵥ (F - 1) *ᵥ ((γ / √c) • (S₀ *ᵥ d)) = γ * √c := by
      rw [dotProduct_mulVec, ← mulVec_transpose, ← hd, dotProduct_smul, ← hc, smul_eq_mul]
      rcases (Real.sqrt_nonneg c).eq_or_lt with h0 | h0
      · rw [← h0]; simp
      · nth_rewrite 2 [← Real.mul_self_sqrt hc0]
        field_simp
    rw [hdz, hmoved]
    have h1 := Real.sqrt_le_sqrt hbig
    nlinarith [mul_le_mul_of_nonneg_left (htri.trans (add_le_add_left h1 _)) hγ]

/-- The states over the step of the linear reach and at its end lie in its two sets. -/
private theorem aux_linearStep (A : Mat 𝕋 n n) {c : Vec 𝕋 n} {G : Mat 𝕋 n mG} {Bm : Mat 𝕋 n mU}
    {uc : Vec 𝕋 mU} {GU : Mat 𝕋 mU q} {cert : Option (Mat 𝕋 n n × Mat 𝕋 n n × 𝕋 × 𝕋)}
    {speed : Bool} {r : 𝕋} {ρ : ℕ} {R : Zonotope (Vec 𝕋 n) × Zonotope (Vec 𝕋 n)}
    (hR : LinProbSys.step_linearStep A c G Bm uc GU cert speed r ρ = some R) {b : Fin mG → ℝ}
    (hb : ∀ i, |b i| ≤ 1) {t : ℝ} (ht : t ∈ Set.Icc 0 (toReal r)) {u : ℝ → Vec ℝ mU}
    (hu : ∀ s ∈ Set.Icc 0 t, ∃ β ∈ Set.Icc (-1 : Vec ℝ q) 1,
      u s = toRealVec uc + toRealMat GU *ᵥ β)
    (hum : AEStronglyMeasurable u (volume.restrict (Set.Icc 0 t))) : -- --- CONCL ---
    let x := exp (t • toRealMat A) *ᵥ (toRealVec c + toRealMat G *ᵥ b)
      + ∫ s in (0:ℝ)..t, exp ((t - s) • toRealMat A) *ᵥ (toRealMat Bm *ᵥ u s)
    x ∈ R.1.toSet ∧ (t = toReal r → x ∈ R.2.toSet) := by -- --- PROOF ---
  intro x
  simp only [LinProbSys.step_linearStep, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq, Zonotope.materialise_eq] at hR
  obtain ⟨sets, hsets, P, hP, rfl⟩ := hR
  let sys : LinearSys 𝕋 n := LinearSys.canonicalFloat A
  obtain ⟨hlen, hall⟩ := sys.reachStandardSoundFloat_outer sets hsets
  have h0 : 0 < sets.length := by omega
  have hP0 : P = sets[0] := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0] at hP
    exact (Option.some.inj hP).symm
  obtain ⟨h1, h2⟩ := hall 0 h0 b hb t (by simpa using ht) _
    ⟨fun s => toRealMat Bm *ᵥ u s, fun s hs => by
        obtain ⟨β, hβ, hus⟩ := hu s hs
        exact ⟨β, hβ, by simp only [hus]⟩,
      (Continuous.matrix_mulVec continuous_const continuous_id).comp_aestronglyMeasurable hum,
      rfl⟩
  -- the output matrix is the identity
  have hI : toRealMat (fun i j : Fin n => if i = j then (FloatOps.one : 𝕋) else FloatOps.zero)
      = 1 := by
    ext i j
    simp only [toRealMat, Matrix.one_apply]
    split_ifs <;> simp [toReal_one, toReal_zero]
  rw [hI, one_mulVec] at h1 h2
  -- the box of the set as generators, unless it is the origin
  have habs : ∀ (Z : Zonotope (Vec 𝕋 n)) {y : Vec ℝ n}, y ∈ Z.toSet →
      y ∈ Z.absorbRoundingIfAny.toSet := fun Z y hy => by
    unfold Zonotope.absorbRoundingIfAny
    split_ifs
    · exact hy
    · exact Zonotope.absorbRounding_outer _ hy
  rw [hP0]
  exact ⟨habs _ (LinearSys.VerifyZono.zonotope_contains _ h1),
    fun hte => habs _ (LinearSys.VerifyZono.zonotope_contains _ (h2 (by simpa using hte)))⟩


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinProbSys.probStepFloat_outer {A : Mat 𝕋 n n} {Bm : Mat 𝕋 n mU} {C : Mat 𝕋 n m}
    {c : Vec 𝕋 n} {G : Mat 𝕋 n mG} {S : Mat 𝕋 n n} {γ : 𝕋} {uc : Vec 𝕋 mU} {GU : Mat 𝕋 mU q}
    {cert : Option (Mat 𝕋 n n × Mat 𝕋 n n × 𝕋 × 𝕋)} {speed : Bool} {r : 𝕋} {ρ k η p : ℕ}
    (hγ : 0 ≤ toReal γ) (hr : 0 ≤ toReal r) {b : Fin mG → ℝ} (hb : ∀ i, |b i| ≤ 1)
    {S₀ : Mat ℝ n n} (hS₀ : S₀.PosSemidef) (hS : (toRealMat S - S₀).PosSemidef)
    {u : ℝ → Vec ℝ mU} (hu : ∀ s ∈ Set.Icc 0 (toReal r), ∃ β ∈ Set.Icc (-1 : Vec ℝ q) 1,
      u s = toRealVec uc + toRealMat GU *ᵥ β)
    (hum : AEStronglyMeasurable u (volume.restrict (Set.Icc 0 (toReal r)))) : -- --- CONCL ---
    let mean := fun t : ℝ => exp (t • toRealMat A) *ᵥ (toRealVec c + toRealMat G *ᵥ b)
      + ∫ s in (0:ℝ)..t, exp ((t - s) • toRealMat A) *ᵥ (toRealMat Bm *ᵥ u s)
    let cov := fun t : ℝ => exp (t • toRealMat A) * S₀ * exp (t • (toRealMat A)ᵀ)
      + noiseCovariance (toRealMat A) (toRealMat C) t
    ∀ R ∈ LinProbSys.probStepFloat A Bm C c G S γ uc GU cert speed r ρ k η p,
      (mean (toReal r) ∈ R.2.1.toSet ∧ (toRealMat R.2.2 - cov (toReal r)).PosSemidef) ∧
        ∀ t ∈ Set.Icc 0 (toReal r), ∀ l : Vec ℝ n, ∃ z ∈ R.1.1.toSet,
          l ⬝ᵥ mean t + toReal γ * √(l ⬝ᵥ cov t *ᵥ l)
            ≤ l ⬝ᵥ z + toReal γ * √(l ⬝ᵥ toRealMat R.1.2 *ᵥ l) := by -- --- PROOF ---
  intro mean cov R hR
  simp only [LinProbSys.probStepFloat, Option.mem_def, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Interval.materialiseMat_eq]
    at hR
  obtain ⟨P, hP, ⟨N, F⟩, hNF, Q, hQ, rfl⟩ := hR
  obtain ⟨hN, hF⟩ := LinProbSys.mem_noiseCovarianceFloat A C r k η _ hNF
  set A' := toRealMat A
  set C' := toRealMat C
  have hSpoint : toRealMat S ∈ (Interval.point S).toSet := fun q => ⟨le_rfl, le_rfl⟩
  have hsym : ∀ {M : Mat ℝ n n}, M.PosSemidef → Mᵀ = M := fun hM => by
    simpa [IsHermitian] using hM.isHermitian
  have hexpT : ∀ t : ℝ, exp (t • A'ᵀ) = (exp (t • A'))ᵀ := fun t => by
    rw [← transpose_smul, Matrix.exp_transpose]
  have hcov : ∀ t, cov t = exp (t • A') * S₀ * (exp (t • A'))ᵀ + noiseCovariance A' C' t :=
    fun t => by rw [← hexpT]
  have hSpsd : (toRealMat S).PosSemidef := by simpa using hS.add hS₀
  have hNr := noiseCovariance_posSemidef A' C' hr
  refine ⟨⟨(aux_linearStep A hP hb ⟨hr, le_rfl⟩ hu hum).2 rfl, ?_⟩, fun t ht l => ?_⟩
  · -- the covariance at the end: that of `S` is below the matrix of its box, that of `S₀` below it
    have hFT : (exp (toReal r • A'))ᵀ ∈
        (⟨F.inf.transpose, F.sup.transpose⟩ : Interval (Mat 𝕋 n n)).toSet :=
      fun q => hF (q.2, q.1)
    have hmem := Interval.matPlus_outer _ _ (Interval.matMul_outer _ _
      (Interval.matMul_outer _ _ hF hSpoint) hFT) hN
    have hcongr : ∀ {M : Mat ℝ n n}, M.PosSemidef →
        (exp (toReal r • A') * M * (exp (toReal r • A'))ᵀ).PosSemidef := fun hM => by
      simpa using hM.mul_mul_conjTranspose_same (exp (toReal r • A'))
    have h1 := Interval.loewnerUpper_posSemidef _ hmem (hsym ((hcongr hSpsd).add hNr))
    have h2 := h1.add (hcongr hS)
    convert h2 using 1
    simp only [hcov, Matrix.mul_sub, Matrix.sub_mul]
    abel
  · -- within the step: the mean, and a move of the confidence set at the start
    have hsub : Set.Icc 0 t ⊆ Set.Icc 0 (toReal r) := Set.Icc_subset_Icc_right ht.2
    have hmean := (aux_linearStep A hP hb ht (fun s hs => hu s (hsub hs))
      (hum.mono_measure (Measure.restrict_mono hsub le_rfl))).1
    have hmem := Interval.matPlus_outer _ _ hSpoint hN
    have hbig : (toRealMat (Interval.matPlus (Interval.point S) N).loewnerUpper
        - (S₀ + noiseCovariance A' C' (toReal r))).PosSemidef := by
      convert (Interval.loewnerUpper_posSemidef _ hmem (hsym (hSpsd.add hNr))).add hS using 1
      abel
    obtain ⟨z, hz, hle⟩ := aux_confidence (F := exp (t • A')) hγ hS₀ hbig
      (noiseCovariance_posSemidef A' C' ht.1) (aux_noise_mono A' C' ht.2) l
    -- the move `(e^{At} - 1) z` is reached from the origin by the constant input `A z`
    set box : Vec 𝕋 n := fun i => mulUp γ (sqrtUp p (maximum FloatOps.zero (S i i))) with hbox
    -- the box holds the confidence set
    have hzb : ∀ i, |z i| ≤ toReal (box i) := by
      intro i
      have h1 : S₀ i i ≤ toReal (S i i) := by
        simpa [toRealMat] using hS.diag_nonneg (i := i)
      have h2 : √(S₀ i i) ≤ toReal (sqrtUp p (maximum FloatOps.zero (S i i))) :=
        (Real.sqrt_le_sqrt (h1.trans (by rw [toReal_maximum]; exact le_max_right _ _))).trans
          (le_sqrtUp p _)
      exact ((hz i).trans (mul_le_mul_of_nonneg_left h2 hγ)).trans (mul_le_mulUp _ _)
    have hbeta : ∃ β ∈ Set.Icc (-1 : Vec ℝ n) 1, z = toRealVec (fun _ : Fin n =>
        (FloatOps.zero : 𝕋)) + toRealMat (diagonalBlock box) *ᵥ β := by
      have h0 : ∀ i, |z i / toReal (box i)| ≤ 1 := fun i => by
        rw [abs_div]
        exact div_le_one_of_le₀ ((hzb i).trans (le_abs_self _)) (abs_nonneg _)
      refine ⟨fun i => z i / toReal (box i), ⟨fun i => (abs_le.mp (h0 i)).1,
        fun i => (abs_le.mp (h0 i)).2⟩, ?_⟩
      funext i
      have hdiag : toRealMat (diagonalBlock box) = Matrix.diagonal (toRealVec box) := by
        ext i j
        exact toReal_diagonalBlock box i j
      rw [hdiag, Pi.add_apply, Matrix.mulVec_diagonal, toRealVec, toRealVec, toReal_zero, zero_add]
      -- a side of length 0 holds the coordinate 0 only
      rcases eq_or_ne (toReal (box i)) 0 with h | h
      · have h1 := hzb i
        rw [h, abs_nonpos_iff] at h1
        rw [h1, h, zero_mul]
      · field_simp
    -- the solution of `y' = A y + A z` from the origin
    have hmove := (aux_linearStep A hQ (b := fun j => j.elim0) (fun j => j.elim0) ht
      (u := fun _ => z) (fun _ _ => hbeta) aestronglyMeasurable_const).1
    have hmz : (exp (t • A') - 1) *ᵥ z ∈ Q.1.toSet := by
      convert hmove using 1
      have h0 : toRealVec (fun _ : Fin n => (FloatOps.zero : 𝕋)) = 0 := funext fun _ => toReal_zero
      have hcomm : Real.MatExp.expIntegral A' t * A' = A' * Real.MatExp.expIntegral A' t :=
        (Commute.tsum_right A' fun i => ((Commute.refl A').pow_right i).smul_right _).symm.eq
      rw [Real.MatExp.expIntegral_constInput _ _ ht.1, mulVec_mulVec, hcomm,
        Real.MatExp.mul_expIntegral, h0]
      simp
    refine ⟨mean t + (exp (t • A') - 1) *ᵥ z, Zonotope.reduceGirard_outer _ _
      (Zonotope.plus_outer _ _ (Set.add_mem_add hmean hmz)), ?_⟩
    have h := add_le_add (le_refl (l ⬝ᵥ mean t)) hle
    rw [← add_assoc, ← dotProduct_add, ← hcov] at h
    exact h

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
