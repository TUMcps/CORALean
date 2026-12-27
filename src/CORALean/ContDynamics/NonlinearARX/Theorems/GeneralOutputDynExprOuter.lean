module

public import CORALean.ContDynamics.NonlinearARX.Definitions.IsLinearized
public import CORALean.ContDynamics.NonlinearARX.Operations.GeneralOutputDynExpr
public import CORALean.ContDynamics.NonlinearARX.Theorems.EvalWindowTrees
public import CORALean.ContDynamics.NonlinearSysDT.Theorems.FloatJacModelOfDynExprEnclosesAt
public import CORALean.ContSet.Interval.Float.Theorems.Basic
public import CORALean.ContSet.Interval.Float.Theorems.MatMulOuter
public import CORALean.ContSet.Interval.Float.Theorems.MatPlusOuter
public import CORALean.ContSet.Interval.Float.Theorems.MatPowOuter
public import CORALean.ContSet.Interval.Float.Theorems.MemPoint
public import CORALean.ContSet.Interval.Float.Theorems.MtimesMem
public import CORALean.ContSet.Interval.Float.Theorems.PlusOuter

@[expose] public section

/-!
# The general output model of a nonlinear ARX model holds the maps of its linearization

Along the real nominal run the window lies in its box, and real matrices in the interval ones give
the deviation of the window from the first window, the inputs and the linearization errors, for the
Jacobians of the step along the run (`IsLinearized`). An outer statement.

## Inputs
* `κ` – tuning of the interval functions
* `K` – number of inputs and errors
* `t` – number of steps
* `f` – trees of the next output
* `y₀` – first `p` outputs
* `u` – input signal
* `y` – outputs of the nominal run

## Hypotheses
* `hK` – every input read is counted
* `h₀` – run starts with `y₀`
* `hy` – run follows the trees

## Conclusion
* where every tree is certified, the window and its exact maps lie in the boxes
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Matrix CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {q m p : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A stored zero matrix. -/
private theorem NonlinearARX.aux_zero_mem {a b : ℕ} :
    (0 : Mat ℝ a b) ∈ (Interval.point fun _ _ => (zero : 𝕋) : Interval (Mat 𝕋 a b)).toSet :=
  fun p => by
    show toReal (zero : 𝕋) ≤ 0 ∧ (0 : ℝ) ≤ toReal (zero : 𝕋)
    rw [toReal_zero]; exact ⟨le_rfl, le_rfl⟩

/-- The columns of the input `j` in the Jacobian by `u(t), …, u(t+p)`. -/
private def NonlinearARX.aux_columns (J : Mat ℝ (p * q) ((p + 1) * m)) (t j : ℕ) :
    Mat ℝ (p * q) m :=
  if h : t ≤ j ∧ j - t < p + 1 then fun s b => J s (finProdFinEquiv (⟨j - t, h.2⟩, b)) else 0

/-- The selection of the last output for the error of the step `t`. -/
private def NonlinearARX.aux_lastAt (𝕋 : Type) [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] (q p t j : ℕ) :
    Mat ℝ (p * q) q :=
  if j = t then toRealMat (NonlinearARX.step_lastBlock 𝕋 q p) else 0

/-- The Jacobian by the inputs of a step, input by input. -/
private theorem NonlinearARX.aux_columns_sum (J : Mat ℝ (p * q) ((p + 1) * m)) (d : ℕ → Vec ℝ m)
    {t K : ℕ} (hK : t + 1 + p ≤ K) : -- --- CONCL ---
    J *ᵥ NonlinearARX.feed p d t
      = ∑ j ∈ Finset.range K, NonlinearARX.aux_columns J t j *ᵥ d j := by -- --- PROOF ---
  rw [← Finset.sum_subset (s₁ := Finset.univ.image fun i : Fin (p + 1) => t + i.val)]
  · rw [Finset.sum_image fun a _ b _ hab => Fin.ext (by simpa using hab)]
    funext s
    rw [Finset.sum_apply]
    show ∑ v : Fin ((p + 1) * m), J s v * NonlinearARX.feed p d t v = _
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := i.isLt
    simp only [NonlinearARX.aux_columns,
      dif_pos (show t ≤ t + i.val ∧ t + i.val - t < p + 1 by omega)]
    simp [mulVec, dotProduct, NonlinearARX.feed]
  -- the inputs that the step reads are the ones counted
  · intro j hj
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (by omega)
  · intro j _ hj
    have : ¬(t ≤ j ∧ j - t < p + 1) := fun hc => hj (Finset.mem_image.mpr
      ⟨⟨j - t, hc.2⟩, Finset.mem_univ _, by simp only; omega⟩)
    rw [NonlinearARX.aux_columns, dif_neg this, zero_mulVec]

/-- The error of the step enters the last output of the window. -/
private theorem NonlinearARX.aux_lastAt_sum (l : ℕ → Vec ℝ q) {t K : ℕ}
    (hK : t < K) : -- --- CONCL ---
    (fun s : Fin (p * q) => if (finProdFinEquiv.symm s).1.val + 1 = p then
        l t (finProdFinEquiv.symm s).2 else 0)
      = ∑ j ∈ Finset.range K, NonlinearARX.aux_lastAt 𝕋 q p t j *ᵥ l j := by -- --- PROOF ---
  rw [Finset.sum_eq_single t (fun j _ hj => by
      rw [NonlinearARX.aux_lastAt, if_neg hj, zero_mulVec])
    (fun hc => absurd (Finset.mem_range.mpr hK) hc)]
  funext s
  rw [NonlinearARX.aux_lastAt, if_pos rfl]
  show _ = ∑ b, toReal (NonlinearARX.step_lastBlock 𝕋 q p s b) * l t b
  rw [Finset.sum_eq_single (finProdFinEquiv.symm s).2]
  · by_cases h : (finProdFinEquiv.symm s).1.val + 1 = p
    · rw [if_pos h, NonlinearARX.step_lastBlock, if_pos ⟨h, rfl⟩, toReal_one, one_mul]
    · rw [if_neg h, NonlinearARX.step_lastBlock, if_neg fun hc => h hc.1, toReal_zero, zero_mul]
  · intro b _ hb
    rw [NonlinearARX.step_lastBlock, if_neg fun hc => hb hc.2.symm, toReal_zero, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- A step on the maps before it, with what the step adds. -/
private theorem NonlinearARX.aux_step_sum {N : ℕ} (K : ℕ) (A P : Mat ℝ N N) (Q B : ℕ → Mat ℝ N m)
    (R E : ℕ → Mat ℝ N q) (e : Vec ℝ N) (d : ℕ → Vec ℝ m) (l : ℕ → Vec ℝ q) : -- --- CONCL ---
    A *ᵥ (P *ᵥ e + ∑ j ∈ Finset.range K, Q j *ᵥ d j + ∑ j ∈ Finset.range K, R j *ᵥ l j)
        + ∑ j ∈ Finset.range K, B j *ᵥ d j + ∑ j ∈ Finset.range K, E j *ᵥ l j
      = (A * P) *ᵥ e + ∑ j ∈ Finset.range K, (if j < K then A * Q j + B j else 0) *ᵥ d j
        + ∑ j ∈ Finset.range K, (if j < K then A * R j + E j else 0) *ᵥ l j := by -- --- PROOF ---
  have hs : ∀ {c : ℕ} (X Y : ℕ → Mat ℝ N c) (v : ℕ → Vec ℝ c),
      ∑ j ∈ Finset.range K, (if j < K then A * X j + Y j else 0) *ᵥ v j
        = ∑ j ∈ Finset.range K, (A * X j) *ᵥ v j + ∑ j ∈ Finset.range K, Y j *ᵥ v j := by
    intro c X Y v
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j hj => by
      rw [if_pos (Finset.mem_range.mp hj), add_mulVec]
  rw [hs, hs, mulVec_add, mulVec_add, mulVec_mulVec, mulVec_sum, mulVec_sum]
  simp only [mulVec_mulVec]
  abel


-- =======================================  MAIN THEOREM  ======================================= --

theorem NonlinearARX.generalOutputDynExpr_outer [ToRat 𝕋] {κ K t : ℕ} {f : Fin q → DynExpr 𝕋}
    {y₀ : Vec 𝕋 (p * q)} {u : ℕ → Vec 𝕋 m} (hK : t + p ≤ K)
    {y : ℕ → Vec ℝ q} (h₀ : NonlinearARX.stack p y 0 = toRealVec y₀)
    (hy : ∀ k i, y (k + p) i
      = (f i).eval (NonlinearARX.stack p y k) (toRealVec
      (NonlinearARX.feed p u k))) : -- --- CONCL ---
    ∀ M ∈ NonlinearARX.generalOutputDynExpr κ f y₀ u K t,
    let step := fun x v (s : Fin (p * q)) => (NonlinearARX.windowTrees f s).eval x v
    let A := fun t => jacobianMat (fun x => step x (toRealVec (NonlinearARX.feed p u t)))
      (NonlinearARX.stack p y t)
    let J := fun t => jacobianMat (fun v => step (NonlinearARX.stack p y t) v)
      (toRealVec (NonlinearARX.feed p u t))
    NonlinearARX.stack p y t ∈ M.W.toSet ∧ ∃ (P : Mat ℝ (p * q) (p * q))
      (Q : ℕ → Mat ℝ (p * q) m) (R : ℕ → Mat ℝ (p * q) q), P ∈ M.A.toSet
      ∧ (∀ j, Q j ∈ (M.B j).toSet) ∧ (∀ j, R j ∈ (M.F j).toSet)
      ∧ ∀ e d l, NonlinearARX.IsLinearized A J e d l →
        e t = P *ᵥ e 0 + ∑ j ∈ Finset.range K, Q j *ᵥ d j
          + ∑ j ∈ Finset.range K, R j *ᵥ l j := by -- --- PROOF ---
  intro M h step A J
  induction t generalizing M with
  | zero =>
    -- the start: the identity, and no input or error
    obtain rfl := Option.some.inj h
    refine ⟨by rw [h₀]; exact Interval.mem_point y₀, 1, fun _ => 0, fun _ => 0, ?_,
      fun _ => NonlinearARX.aux_zero_mem, fun _ => NonlinearARX.aux_zero_mem, fun e d l _ => ?_⟩
    · have := Interval.matPow_outer (Interval.point (diagonalBlock fun _ => (one : 𝕋)))
        (Interval.mem_point (diagonalBlock fun _ : Fin (p * q) => (one : 𝕋))) 0
      rw [pow_zero] at this
      exact this
    · simp
  | succ t ih =>
    obtain ⟨M', hM', hstep⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hW, P, Q, R, hP, hQ, hR, hmap⟩ := ih (by omega) M' hM'
    simp only [NonlinearARX.step_nextWindowMaps] at hstep
    split_ifs at hstep with hc
    obtain rfl := Option.some.inj hstep
    -- the model holds the step and its Jacobians on the boxes of the run
    have hE := NonlinearSysDT.FloatJacModel.ofDynExpr_enclosesAt hc
    have hu := Interval.mem_point (NonlinearARX.feed p u t)
    have hA : A t ∈ _ := hE.jacX_mem _ hW _ hu
    have hJ : J t ∈ _ := hE.jacU_mem _ hW _ hu
    -- the columns of the input `j`, and the error of the step
    let B : ℕ → Mat ℝ (p * q) m := NonlinearARX.aux_columns (J t) t
    let E : ℕ → Mat ℝ (p * q) q := NonlinearARX.aux_lastAt 𝕋 q p t
    refine ⟨?_, A t * P, fun j => if j < K then A t * Q j + B j else 0,
      fun j => if j < K then A t * R j + E j else 0, ?_, fun j => ?_, fun j => ?_,
      fun e d l he => ?_⟩
    -- the window, then the maps in their boxes
    · have e : NonlinearARX.stack p y (t + 1) = fun s => (NonlinearARX.windowTrees f s).eval
          (NonlinearARX.stack p y t) (toRealVec (NonlinearARX.feed p u t)) :=
        funext (NonlinearARX.eval_windowTrees f t (hy t))
      rw [e]
      exact hE.f_mem _ hW _ hu
    · rw [Interval.materialiseMat_eq]; exact Interval.matMul_outer _ _ hA hP
    -- the inputs
    · dsimp only
      split_ifs with hj
      · simp only [Vector.getElem_ofFn, Interval.materialiseMat_eq]
        refine Interval.matPlus_outer _ _ (Interval.matMul_outer _ _ hA (hQ j)) ?_
        simp only [B, NonlinearARX.aux_columns, NonlinearARX.step_inputBlock]
        split_ifs with hb
        · exact Interval.mem_mat_iff.2 fun s b => Interval.mem_mat_iff.1 hJ s _
        · exact NonlinearARX.aux_zero_mem
      · exact NonlinearARX.aux_zero_mem
    -- the errors
    · dsimp only
      split_ifs with hj
      · simp only [Vector.getElem_ofFn, Interval.materialiseMat_eq]
        refine Interval.matPlus_outer _ _ (Interval.matMul_outer _ _ hA (hR j)) ?_
        simp only [E, NonlinearARX.aux_lastAt]
        split_ifs
        exacts [Interval.mem_point _, NonlinearARX.aux_zero_mem]
      · exact NonlinearARX.aux_zero_mem
    · -- the deviation after the step
      rw [he t, hmap e d l he, NonlinearARX.aux_columns_sum (J t) d hK,
        NonlinearARX.aux_lastAt_sum (𝕋 := 𝕋) (p := p) l (show t < K by omega)]
      exact NonlinearARX.aux_step_sum K (A t) P Q B R E (e 0) d l

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
