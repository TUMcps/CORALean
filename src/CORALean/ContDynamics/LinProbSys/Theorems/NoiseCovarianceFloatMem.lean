module

public import CORALean.ContDynamics.LinProbSys.Operations.NoiseCovarianceFloat
public import CORALean.ContDynamics.LinProbSys.Theorems.NoiseCovarianceAdd
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.ExpIntervalInvNatFloatMem
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.ExpIntervalTaylorSeriesFloatOuter
public import CORALean.ContDynamics.LinearSys.Theorems.NoiseCovarianceVanLoan
public import CORALean.ContSet.Interval.Float.Theorems.MatMulOuter
public import CORALean.ContSet.Interval.Float.Theorems.MatPlusOuter
public import CORALean.ContSet.Interval.Float.Theorems.SmulOuter

@[expose] public section

/-!
# The float noise covariance holds the exact one

`Σ_s(r)` and `e^{Ar}` lie in the two boxes of `LinProbSys.noiseCovarianceFloat`: the blocks of the
exponential by `exp_vanLoan`, the doublings by `noiseCovariance_add`.

## Inputs
* `A` – system matrix
* `C` – noise matrix
* `r` – step
* `k` – number of halvings
* `η` – order of the series

## Hypotheses
* none

## Conclusion
* the covariance of the noise and the flow lie in the boxes
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Matrix NormedSpace CORALean.Float
open FloatOps (ltStrict)
open SoundFloatArithmetic

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The transposes of the members of a box. -/
private theorem aux_mem_transpose {I : Interval (Mat 𝕋 n n)} {M : Mat ℝ n n}
    (h : M ∈ I.toSet) :
    Mᵀ ∈ (⟨I.inf.transpose, I.sup.transpose⟩ : Interval (Mat 𝕋 n n)).toSet :=
  fun q => h (q.2, q.1)

/-- `2ᵏ h` from `h` by doubling. -/
private theorem aux_doubling (A : Mat 𝕋 n n) (C : Mat 𝕋 n m) (k : ℕ) (h : ℝ)
    {N F : Interval (Mat 𝕋 n n)}
    (hN : noiseCovariance (toRealMat A) (toRealMat C) h ∈ N.toSet)
    (hF : exp (h • toRealMat A) ∈ F.toSet) : -- --- CONCL ---
    let R := LinProbSys.step_noiseDoubling k N F
    noiseCovariance (toRealMat A) (toRealMat C) (2 ^ k * h) ∈ R.1.toSet ∧
      exp ((2 ^ k * h) • toRealMat A) ∈ R.2.toSet := by -- --- PROOF ---
  induction k generalizing h N F with
  | zero => simpa [LinProbSys.step_noiseDoubling] using ⟨hN, hF⟩
  | succ k ih =>
    have hT := aux_mem_transpose hF
    rw [← Matrix.exp_transpose, transpose_smul] at hT
    have h2 : exp ((2 * h) • toRealMat A) = exp (h • toRealMat A) * exp (h • toRealMat A) := by
      rw [two_mul, add_smul, Matrix.exp_add_of_commute _ _ (Commute.refl _)]
    have key := ih (2 * h) (N := (Interval.matPlus N (Interval.matMul (Interval.matMul F N)
      ⟨F.inf.transpose, F.sup.transpose⟩))) (F := Interval.matMul F F) (by
        rw [two_mul, noiseCovariance_add, add_comm]
        exact Interval.matPlus_outer _ _ hN
          (Interval.matMul_outer _ _ (Interval.matMul_outer _ _ hF hN) hT))
      (by rw [h2]; exact Interval.matMul_outer _ _ hF hF)
    simp only [LinProbSys.step_noiseDoubling, Interval.materialiseMat_eq]
    rw [pow_succ, mul_assoc]
    exact key

/-- The real matrix `[-A C Cᵀ; 0 Aᵀ]` over `n + n`. -/
private noncomputable abbrev aux_blocks (A : Mat ℝ n n) (C : Mat ℝ n m) :
    Mat ℝ (n + n) (n + n) :=
  Matrix.reindexAlgEquiv ℝ ℝ finSumFinEquiv (fromBlocks (-A) (C * C.transpose) 0 A.transpose)

/-- The exponential of the matrix over `n + n`, by `exp_vanLoan`. -/
private theorem aux_exp_blocks (A : Mat ℝ n n) (C : Mat ℝ n m) (t : ℝ) :
    exp (t • aux_blocks A C) = Matrix.reindexAlgEquiv ℝ ℝ finSumFinEquiv
      (fromBlocks (exp (t • -A)) (exp (t • -A) * noiseCovariance A C t) 0
        (exp (t • A.transpose))) := by
  rw [← exp_vanLoan, aux_blocks, ← map_smul]
  exact (map_exp (Matrix.reindexAlgEquiv ℝ ℝ (finSumFinEquiv (m := n) (n := n)))
    (Continuous.matrix_reindex continuous_id _ _) _).symm

/-- The two blocks on the right of a matrix over `n + n`. -/
private theorem aux_block_entries (P Q R S : Mat ℝ n n) (i j : Fin n) : -- --- CONCL ---
    let X := Matrix.reindexAlgEquiv ℝ ℝ finSumFinEquiv (fromBlocks P Q R S)
    X (Fin.castAdd n i) (Fin.natAdd n j) = Q i j ∧ X (Fin.natAdd n i) (Fin.natAdd n j) = S i j
    := by -- --- PROOF ---
  constructor
  · show fromBlocks P Q R S (finSumFinEquiv.symm _) (finSumFinEquiv.symm _) = _
    rw [finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_castAdd]
    rfl
  · show fromBlocks P Q R S (finSumFinEquiv.symm _) (finSumFinEquiv.symm _) = _
    rw [finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_natAdd]
    rfl

/-- The real matrix lies in the box of the blocks. -/
private theorem aux_mem_blocks (A : Mat 𝕋 n n) (C : Mat 𝕋 n m) : -- --- CONCL ---
    aux_blocks (toRealMat A) (toRealMat C) ∈ (LinProbSys.step_noiseBlocks A C).toSet
    := by -- --- PROOF ---
  have hQ : toRealMat C * (toRealMat C).transpose ∈
      (Interval.matMul (Interval.point C) (Interval.point C.transpose)).toSet :=
    Interval.matMul_outer _ _ (fun q => ⟨le_rfl, le_rfl⟩) (fun q => ⟨le_rfl, le_rfl⟩)
  rintro ⟨i, j⟩
  show toReal _ ≤ aux_blocks _ _ i j ∧ aux_blocks _ _ i j ≤ toReal _
  simp only [LinProbSys.step_noiseBlocks, Interval.materialiseMat_eq, aux_blocks,
    Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply]
  induction i using Fin.addCases with
  | left a =>
    induction j using Fin.addCases with
    | left b =>
      simp only [Fin.addCases_left, finSumFinEquiv_symm_apply_castAdd, fromBlocks_apply₁₁,
        Matrix.neg_apply, toRealMat]
      exact ⟨(toReal_neg _).le, (toReal_neg _).ge⟩
    | right b =>
      simp only [Fin.addCases_left, Fin.addCases_right, finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₁₂]
      exact hQ (a, b)
  -- the lower blocks
  | right a =>
    induction j using Fin.addCases with
    | left b =>
      simp only [Fin.addCases_left, Fin.addCases_right, finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₂₁, Matrix.zero_apply, toReal_zero]
      exact ⟨le_rfl, le_rfl⟩
    | right b =>
      simp only [Fin.addCases_right, finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₂₂,
        Matrix.transpose_apply, toRealMat]
      exact ⟨le_rfl, le_rfl⟩


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinProbSys.mem_noiseCovarianceFloat (A : Mat 𝕋 n n) (C : Mat 𝕋 n m) (r : 𝕋)
    (k η : ℕ) : -- --- CONCL ---
    ∀ R ∈ LinProbSys.noiseCovarianceFloat A C r k η,
      noiseCovariance (toRealMat A) (toRealMat C) (toReal r) ∈ R.1.toSet ∧
        exp (toReal r • toRealMat A) ∈ R.2.toSet := by -- --- PROOF ---
  intro R hR
  unfold LinProbSys.noiseCovarianceFloat at hR
  split_ifs at hR with hc
  · simp at hR
  have hc' : 0 < toReal (nsmulDown (2 ^ k) (FloatOps.one : 𝕋)) := by
    have := toReal_lt_of_ltStrict (by simpa using hc :
      ltStrict FloatOps.zero (nsmulDown (2 ^ k) (FloatOps.one : 𝕋)) = true)
    rwa [toReal_zero] at this
  simp only [Interval.materialiseMat_eq, Option.mem_def, Option.map_eq_some_iff] at hR
  obtain ⟨E, hE, rfl⟩ := hR
  -- the exponential over `h = r / 2ᵏ` lies in its box
  set h : ℝ := ((2 ^ k : ℕ) : ℝ)⁻¹ * toReal r with hh
  have hexp := MatExp.expIntervalTaylorSeries_outer _ η E hE _ (MatExp.mem_invNatSmul (2 ^ k) _ hc'
    (Interval.smul_outer (le_refl (toReal r)) le_rfl _ (aux_mem_blocks A C)))
  rw [smul_smul, ← hh, aux_exp_blocks] at hexp
  -- its blocks
  have hF : exp (h • toRealMat A) ∈ (⟨fun i j => E.inf (Fin.natAdd n j) (Fin.natAdd n i),
      fun i j => E.sup (Fin.natAdd n j) (Fin.natAdd n i)⟩ : Interval (Mat 𝕋 n n)).toSet := by
    rintro ⟨i, j⟩
    have h1 := hexp (Fin.natAdd n j, Fin.natAdd n i)
    have e := (aux_block_entries (exp (h • -toRealMat A)) (exp (h • -toRealMat A)
      * noiseCovariance (toRealMat A) (toRealMat C) h) 0 (exp (h • (toRealMat A)ᵀ)) j i).2
    have h2 : exp (h • toRealMat A) i j = exp (h • (toRealMat A).transpose) j i := by
      rw [← transpose_smul, Matrix.exp_transpose, transpose_apply]
    have e' := e.trans h2.symm
    exact ⟨h1.1.trans_eq e', e'.symm.trans_le h1.2⟩
  -- the block above
  have hG : exp (h • -toRealMat A) * noiseCovariance (toRealMat A) (toRealMat C) h ∈
      (⟨fun i j => E.inf (Fin.castAdd n i) (Fin.natAdd n j),
        fun i j => E.sup (Fin.castAdd n i) (Fin.natAdd n j)⟩ : Interval (Mat 𝕋 n n)).toSet := by
    rintro ⟨i, j⟩
    have h1 := hexp (Fin.castAdd n i, Fin.natAdd n j)
    have e := (aux_block_entries (exp (h • -toRealMat A)) (exp (h • -toRealMat A)
      * noiseCovariance (toRealMat A) (toRealMat C) h) 0 (exp (h • (toRealMat A)ᵀ)) i j).1
    exact ⟨h1.1.trans_eq e, e.symm.trans_le h1.2⟩
  have hN := Interval.matMul_outer _ _ hF hG
  have hinv : exp (h • toRealMat A) * exp (h • -toRealMat A) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _
      (((Commute.refl (toRealMat A)).neg_right.smul_left h).smul_right h)]
    simp
  rw [← Matrix.mul_assoc, hinv, Matrix.one_mul] at hN
  -- the doublings
  have hd := aux_doubling A C k h hN hF
  have hr : (2 : ℝ) ^ k * h = toReal r := by
    rw [hh]
    push_cast
    field_simp
  simpa only [hr] using hd

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
