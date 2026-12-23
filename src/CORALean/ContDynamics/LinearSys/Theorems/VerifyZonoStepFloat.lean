module

public import CORALean.ContDynamics.LinearSys.Definitions.IsVerifyZonoInvariant
public import CORALean.ContDynamics.LinearSys.Definitions.IsVerifyZonoLevel
public import CORALean.ContDynamics.LinearSys.Definitions.IsVerifyZonoWeighted
public import CORALean.ContDynamics.LinearSys.Theorems.VerifyZonoStepFloatWeight
public import CORALean.ContDynamics.LinearSys.Definitions.Basic
public import CORALean.ContDynamics.LinearSys.Operations.VerifyZonoStepFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.MulExpIntegralEq
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.NormLeOfSumAbsLe
public import CORALean.ContDynamics.LinearSys.Theorems.ExpIntegralAddMulVec
public import CORALean.ContDynamics.LinearSys.Theorems.InputReachMono
public import CORALean.ContDynamics.LinearSys.Theorems.InputReachSeparationEq
public import CORALean.ContDynamics.LinearSys.Theorems.VerifyGirardReduceFloat
public import CORALean.ContDynamics.LinearSys.Theorems.VerifyZonoGenSetAppend
public import CORALean.ContSet.Interval.Float.Theorems.AbsLeMagnitude
public import CORALean.ContSet.Interval.Float.Theorems.MatMulOuter
public import CORALean.ContSet.Interval.Float.Theorems.MemPoint
public import Mathlib.Data.List.Forall2

@[expose] public section

/-!
# `LinearSys.verifyZonoStepFloat` keeps the enclosure

From a state enclosing the system at `t` (`LinearSys.IsVerifyZonoInvariant`) and enclosures of the
step size (`LinearSys.IsVerifyZonoLevel`), a step gives a state enclosing it at `t + Δt`, and a full
step output sets holding `C x(t + τ)`, `τ ∈ [0, Δt]`, and `C x(t + Δt)` at the initial set's
coefficients. The carried error is `(e^{AΔt} − D) z + e^{AΔt} ε` and the widths; `P^V(t + Δt) =
e^{tA} P^V(Δt) + P^V(t)`, carried by `Φ` within `φ βU`. With `λ = τ/Δt`, `x(t + τ) = (1 − λ) z +
λ (z' + R) + κ + ((1 − λ) I + F_τ) ε`, `R` the carried residual: CORA's `linComb` plus boxes. The
curvature `κ` is `F_τ z + G_τ u₀` or, the same as `F_τ = G_τ A`, `G_τ (A z + u₀)`. The input at
`t + τ` lies in its set at `t + Δt`. An accepted certificate carries the errors in its weight too.

## Inputs
* `sys` – linear system
* `s` – positive float scales
* `u0r` – constant input
* `Mr` – generators of the varying input
* `C` – float output matrix
* `full` – whether the sets are computed
* `Lv` – enclosures of the step size
* `c₀` – center of the initial set
* `G₀` – generators of the initial set
* `t` – time of the state
* `st` – float state at `t`
* `cert` – Lyapunov certificate `(P, L, a, σ)` of `A`, if any
* `budget` – budget of the reduction

## Hypotheses
* `hs` – the scales are positive
* `hL` – the enclosures hold what the step needs
* `hinv` – the state encloses the system at `t`
* `hwt` – with an accepted certificate, its weighted bounds hold at `t`

## Conclusion
* the returned state encloses the system at `t + Δt` (in the weight too), a full step has sets, and
  they hold every output over the step and at its end, at the coefficients of its initial state
-/

-- Authors:       Claude Opus 5.5, Claude Opus 5.6
-- Written:       18-November-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic Matrix NormedSpace

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m p q : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A left fold of upward additions is at least its seed plus the sum of the terms. -/
private theorem LinearSys.aux_le_foldl {α : Type} (f : α → 𝕋) : -- --- CONCL ---
    ∀ (L : List α) (a : 𝕋),
      toReal a + (L.map fun x => toReal (f x)).sum
        ≤ toReal (L.foldl (fun acc x => addUp acc (f x)) a) := by -- --- PROOF ---
  intro L
  induction L with
  | nil => intro a; simp
  | cons x L ih =>
    intro a
    simp only [List.map_cons, List.sum_cons, List.foldl_cons]
    have := ih (addUp a (f x))
    linarith [add_le_addUp a (f x)]

/-- A point of a box is within the half-width of its midpoint. -/
private theorem LinearSys.aux_mid {I : Interval (Vec 𝕋 n)} {x : Vec ℝ n} (hx : x ∈ I.toSet)
    (i : Fin n) : -- --- CONCL ---
    |x i - toReal ((LinearSys.step_verifyMidFloat I).1 i)|
      ≤ toReal ((LinearSys.step_verifyMidFloat I).2 i) := by -- --- PROOF ---
  obtain ⟨h1, h2⟩ := (Interval.mem_vec_iff.mp hx) i
  simp only [LinearSys.step_verifyMidFloat, Interval.materialise_eq, Interval.point]
  set mid := addUp (I.inf i) (halfUp (subUp (I.sup i) (I.inf i)))
  rw [toReal_maximum, abs_le]
  have a := sub_le_subUp (I.sup i) mid
  have b := sub_le_subUp mid (I.inf i)
  constructor
  · linarith [le_max_right (toReal (subUp (I.sup i) mid)) (toReal (subUp mid (I.inf i)))]
  · linarith [le_max_left (toReal (subUp (I.sup i) mid)) (toReal (subUp mid (I.inf i)))]

/-- The real product `M x` is within the half-width of the midpoint of its box. -/
private theorem LinearSys.aux_mulVec (M : Mat 𝕋 q n) (x : Vec 𝕋 n)
    (i : Fin q) : -- --- CONCL ---
    |(toRealMat M *ᵥ toRealVec x) i - toReal ((LinearSys.step_verifyMulVecFloat M x).1 i)|
      ≤ toReal ((LinearSys.step_verifyMulVecFloat M x).2 i) := by -- --- PROOF ---
  set X : Mat 𝕋 n 1 := fun l _ => x l with hX
  have hmem := Interval.matMul_outer (Interval.point M) (Interval.point X)
    (Interval.mem_point M) (Interval.mem_point X)
  refine LinearSys.aux_mid (I := ⟨fun l => (Interval.matMul (Interval.point M)
    (Interval.point X)).inf l 0, fun l => (Interval.matMul
    (Interval.point M) (Interval.point X)).sup l 0⟩) (fun l => ?_) i
  have h := (Interval.mem_mat_iff.mp hmem) l 0
  simp only [realImage_mat] at h
  have he : (toRealMat M * toRealMat X) l 0 = (toRealMat M *ᵥ toRealVec x) l := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, toRealMat, toRealVec, hX]
  rw [he] at h
  exact h

/-- Generators each within a half-width of a float one span points within the sum of the
half-widths of points the float ones span. -/
private theorem LinearSys.aux_approx {L : List (Vec ℝ n)} {M : List (Vec 𝕋 n × Vec 𝕋 n)}
    (hLM : List.Forall₂ (fun g p => ∀ i, |g i - toReal (p.1 i)| ≤ toReal (p.2 i))
      L M) : -- --- CONCL ---
    ∀ {y : Vec ℝ n}, y ∈ LinearSys.verifyZonoGenSet L →
      ∃ y' ∈ LinearSys.verifyZonoGenSet ((M.map Prod.fst).map toRealVec),
        ∀ i, |y i - y' i| ≤ (M.map fun p => toReal (p.2 i)).sum := by -- --- PROOF ---
  induction hLM with
  | nil =>
    intro y hy
    exact ⟨0, rfl, fun i => by have : y = 0 := hy; simp [this]⟩
  | @cons g pr L' M' hgp _ ih =>
    intro y hy
    obtain ⟨β, hβ, z, hz, rfl⟩ := hy
    obtain ⟨z', hz', hzz⟩ := ih hz
    refine ⟨β • toRealVec pr.1 + z', ⟨β, hβ, z', hz', rfl⟩, fun i => ?_⟩
    simp only [List.map_cons, List.sum_cons, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : |β * g i - β * toRealVec pr.1 i| ≤ toReal (pr.2 i) := by
      rw [← mul_sub, abs_mul]
      exact le_trans (mul_le_mul_of_nonneg_right hβ (abs_nonneg _)) (by rw [one_mul]; exact hgp i)
    have := abs_add_le (β * g i - β * toRealVec pr.1 i) (z i - z' i)
    have heq : β * g i + z i - (β * toRealVec pr.1 i + z' i)
        = (β * g i - β * toRealVec pr.1 i) + (z i - z' i) := by ring
    rw [heq]
    linarith [hzz i]

/-- `aux_approx` at given first coefficients. -/
private theorem LinearSys.aux_approxAt {b : List ℝ} (hb : ∀ β ∈ b, |β| ≤ 1) : -- --- CONCL ---
    ∀ {L : List (Vec ℝ n)} {M : List (Vec 𝕋 n × Vec 𝕋 n)},
      List.Forall₂ (fun g p => ∀ i, |g i - toReal (p.1 i)| ≤ toReal (p.2 i)) L M →
      ∀ {y : Vec ℝ n}, y ∈ LinearSys.verifyZonoGenAt b L →
        ∃ y' ∈ LinearSys.verifyZonoGenAt b ((M.map Prod.fst).map toRealVec),
          ∀ i, |y i - y' i| ≤ (M.map fun p => toReal (p.2 i)).sum := by -- --- PROOF ---
  induction b with
  | nil => exact fun hLM _ hy => LinearSys.aux_approx hLM hy
  | cons β b ih =>
    intro L M hLM y hy
    cases hLM with
    | nil => exact absurd hy (Set.notMem_empty y)
    | @cons g pr L' M' hgp hLM' =>
      -- the first generator within its half-width, the rest by induction
      obtain ⟨z, hz, rfl⟩ := hy
      obtain ⟨z', hz', hzz⟩ := ih (fun γ h => hb γ (by simp [h])) hLM' hz
      refine ⟨β • toRealVec pr.1 + z', ⟨z', hz', rfl⟩, fun i => ?_⟩
      simp only [List.map_cons, List.sum_cons, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : |β * g i - β * toRealVec pr.1 i| ≤ toReal (pr.2 i) := by
        rw [← mul_sub, abs_mul]
        exact le_trans (mul_le_mul_of_nonneg_right (hb β (by simp)) (abs_nonneg _))
          (by rw [one_mul]; exact hgp i)
      have := abs_add_le (β * g i - β * toRealVec pr.1 i) (z i - z' i)
      rw [show β * g i + z i - (β * toRealVec pr.1 i + z' i)
        = (β * g i - β * toRealVec pr.1 i) + (z i - z' i) by ring]
      linarith [hzz i]

omit [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] in
/-- A linear map carries the span of generators into the span of their images. -/
private theorem LinearSys.aux_genSet_mulVec (C : Mat ℝ q n) : -- --- CONCL ---
    ∀ (L : List (Vec ℝ n)) {y : Vec ℝ n}, y ∈ LinearSys.verifyZonoGenSet L →
      C *ᵥ y ∈ LinearSys.verifyZonoGenSet (L.map (C *ᵥ ·)) := by -- --- PROOF ---
  intro L
  induction L with
  | nil => intro y hy; have : y = 0 := hy; simp [this, LinearSys.verifyZonoGenSet]
  | cons g L ih =>
    intro y hy
    obtain ⟨β, hβ, z, hz, rfl⟩ := hy
    exact ⟨β, hβ, C *ᵥ z, ih hz, by rw [Matrix.mulVec_add, Matrix.mulVec_smul]⟩

omit [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] in
/-- A linear map keeps the given first coefficients. -/
private theorem LinearSys.aux_genAt_mulVec (C : Mat ℝ q n) : -- --- CONCL ---
    ∀ (b : List ℝ) (L : List (Vec ℝ n)) {y : Vec ℝ n}, y ∈ LinearSys.verifyZonoGenAt b L →
      C *ᵥ y ∈ LinearSys.verifyZonoGenAt b (L.map (C *ᵥ ·)) := by -- --- PROOF ---
  intro b
  induction b with
  | nil => exact fun L _ hy => LinearSys.aux_genSet_mulVec C L hy
  | cons β b ih =>
    intro L y hy
    cases L with
    | nil => exact absurd hy (Set.notMem_empty y)
    | cons g L =>
      obtain ⟨z, hz, rfl⟩ := hy
      exact ⟨C *ᵥ z, ih L hz, by rw [Matrix.mulVec_add, Matrix.mulVec_smul]⟩

omit [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] in
/-- A combination of generators is the point at its coefficients. -/
private theorem LinearSys.aux_sum_smul_mem_genAt {k : ℕ} (f : Fin k → Vec ℝ n)
    (α : Fin k → ℝ) : -- --- CONCL ---
    ∑ j, α j • f j ∈ LinearSys.verifyZonoGenAt (List.ofFn α) (List.ofFn f) := by -- --- PROOF ---
  induction k with
  | zero => simp [LinearSys.verifyZonoGenAt, LinearSys.verifyZonoGenSet]
  | succ k ih =>
    rw [List.ofFn_succ, List.ofFn_succ, Fin.sum_univ_succ]
    exact ⟨_, ih (fun j => f j.succ) (fun j => α j.succ), rfl⟩

omit [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] in
/-- A combination of generators with coefficients in `[-1, 1]` lies in their span. -/
private theorem LinearSys.aux_sum_smul_mem_genSet {k : ℕ} (f : Fin k → Vec ℝ n)
    {α : Fin k → ℝ} (hα : ∀ j, |α j| ≤ 1) : -- --- CONCL ---
    ∑ j, α j • f j ∈ LinearSys.verifyZonoGenSet (List.ofFn f) := by -- --- PROOF ---
  induction k with
  | zero => simp [LinearSys.verifyZonoGenSet]
  | succ k ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ]
    exact ⟨α 0, hα 0, _, ih (fun j => f j.succ) (fun j => hα j.succ), rfl⟩

omit [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] in
/-- Generators appended to a list keep its first coefficients. -/
private theorem LinearSys.aux_genAt_append {L₂ : List (Vec ℝ n)} {y : Vec ℝ n}
    (hy : y ∈ LinearSys.verifyZonoGenSet L₂) : -- --- CONCL ---
    ∀ (b : List ℝ) (L₁ : List (Vec ℝ n)), ∀ x ∈ LinearSys.verifyZonoGenAt b L₁,
      x + y ∈ LinearSys.verifyZonoGenAt b (L₁ ++ L₂) := by -- --- PROOF ---
  intro b
  induction b with
  | nil => exact fun L₁ x hx => LinearSys.add_mem_verifyZonoGenSet_append hx hy
  | cons β b ih =>
    intro L₁ x hx
    cases L₁ with
    | nil => exact absurd hx (Set.notMem_empty x)
    | cons g L =>
      -- keep `β g`, carry the rest
      obtain ⟨x', hx', rfl⟩ := hx
      exact ⟨x' + y, ih L x' hx', by rw [add_assoc]⟩

/-- A zonotope from boxes holds the center, the spans and the box it is given. -/
private theorem LinearSys.aux_ofBoxes {cen : Interval (Vec 𝕋 n)}
    {cols : List (Interval (Vec 𝕋 n))} {P : List (Vec 𝕋 n)} {rad : Vec 𝕋 n} {c : Vec ℝ n}
    (hc : c ∈ cen.toSet) {L : List (Vec ℝ n)} (hL : List.Forall₂ (fun g I => g ∈ I.toSet) L cols)
    {y₁ y₂ e : Vec ℝ n} {b : List ℝ} (hb : ∀ β ∈ b, |β| ≤ 1)
    (hy₁ : y₁ ∈ LinearSys.verifyZonoGenAt b L)
    (hy₂ : y₂ ∈ LinearSys.verifyZonoGenSet (P.map toRealVec))
    (he : ∀ i, |e i| ≤ toReal (rad i)) : -- --- CONCL ---
    c + y₁ + y₂ + e
      ∈ (LinearSys.step_verifyZonoOfBoxesFloat cen cols P rad).toSetAt b := by -- --- PROOF ---
  have hLM : List.Forall₂ (fun g p => ∀ i, |g i - toReal (p.1 i)| ≤ toReal (p.2 i)) L
      (cols.map LinearSys.step_verifyMidFloat) := by
    rw [List.forall₂_map_right_iff]
    exact hL.imp fun g I hg i => LinearSys.aux_mid hg i
  obtain ⟨y', hy', hyy⟩ := LinearSys.aux_approxAt hb hLM hy₁
  refine ⟨y' + y₂, ?_, (c - toRealVec (LinearSys.step_verifyMidFloat cen).1) + (y₁ - y') + e,
    fun i => ?_, by unfold LinearSys.step_verifyZonoOfBoxesFloat; dsimp only; abel⟩
  · unfold LinearSys.step_verifyZonoOfBoxesFloat
    dsimp only
    rw [List.map_append]
    exact LinearSys.aux_genAt_append hy₂ _ _ _ hy'
    -- the center, the spans' half-widths and the box, rounded up
  · unfold LinearSys.step_verifyZonoOfBoxesFloat
    dsimp only
    simp only [Interval.materialise_eq, Interval.point, Pi.add_apply, Pi.sub_apply]
    have h0 := LinearSys.aux_mid hc i
    have hf := LinearSys.aux_le_foldl (fun x : Vec 𝕋 n × Vec 𝕋 n => x.2 i)
      (cols.map LinearSys.step_verifyMidFloat) zero
    rw [toReal_zero, zero_add] at hf
    have ha := add_le_addUp (rad i) ((LinearSys.step_verifyMidFloat cen).2 i)
    have hb := add_le_addUp (addUp (rad i) ((LinearSys.step_verifyMidFloat cen).2 i))
      ((cols.map LinearSys.step_verifyMidFloat).foldl (fun acc x => addUp acc (x.2 i)) zero)
    have := abs_add_le (c i - toRealVec (LinearSys.step_verifyMidFloat cen).1 i + (y₁ i - y' i))
      (e i)
    have := abs_add_le (c i - toRealVec (LinearSys.step_verifyMidFloat cen).1 i) (y₁ i - y' i)
    simp only [toRealVec] at *
    linarith [hyy i, he i]

/-- The image `C T` holds `C x` for every point `x` of `T`. -/
private theorem LinearSys.aux_map (C : Mat 𝕋 q n) {T : LinearSys.VerifyZono 𝕋 n} {x : Vec ℝ n}
    {b : List ℝ} (hb : ∀ β ∈ b, |β| ≤ 1) (hx : x ∈ T.toSetAt b) : -- --- CONCL ---
    toRealMat C *ᵥ x ∈ (LinearSys.step_verifyZonoMapFloat C T).toSetAt b := by -- --- PROOF ---
  obtain ⟨y, hy, e, he, rfl⟩ := hx
  set cm := LinearSys.step_verifyMulVecFloat C T.c
  set gm := T.G.map (LinearSys.step_verifyMulVecFloat C)
  set bm := (List.finRange n).map fun i =>
    LinearSys.step_verifyMulVecFloat C fun l => if l = i then T.r i else zero
  -- the generators' images, then the box as the generators `C eᵢ rᵢ`
  have hG : List.Forall₂ (fun g p => ∀ i, |g i - toReal (p.1 i)| ≤ toReal (p.2 i))
      ((T.G.map toRealVec).map (toRealMat C *ᵥ ·)) gm := by
    rw [List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact List.forall₂_same.mpr fun g _ i => LinearSys.aux_mulVec C g i
  set ub : Fin n → Vec ℝ n := fun i l => if l = i then toReal (T.r i) else 0
  have hB : List.Forall₂ (fun g p => ∀ i, |g i - toReal (p.1 i)| ≤ toReal (p.2 i))
      ((List.finRange n).map fun i => toRealMat C *ᵥ ub i) bm := by
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.mpr fun i _ l => ?_
    have h := LinearSys.aux_mulVec C (fun l => if l = i then T.r i else zero) l
    have hu : toRealVec (fun l => if l = i then T.r i else (zero : 𝕋)) = ub i := by
      funext l; simp only [toRealVec, ub]; split_ifs <;> simp [toReal_zero]
    rwa [hu] at h
  obtain ⟨y', hy', hyy⟩ := LinearSys.aux_approxAt hb hG (LinearSys.aux_genAt_mulVec _ _ _ hy)
  -- `C e = Σᵢ βᵢ C eᵢ rᵢ`
  have hbe : toRealMat C *ᵥ e ∈ LinearSys.verifyZonoGenSet
      ((List.finRange n).map fun i => toRealMat C *ᵥ ub i) := by
    set β : Fin n → ℝ := fun i => if toReal (T.r i) = 0 then 0 else e i / toReal (T.r i)
    have hβ : ∀ i, |β i| ≤ 1 := by
      intro i
      simp only [β]
      split_ifs with h0
      · simp
      · have hr : 0 < toReal (T.r i) := lt_of_le_of_ne (le_trans (abs_nonneg _) (he i))
          (Ne.symm h0)
        rw [abs_div, abs_of_pos hr, div_le_one hr]
        exact he i
    -- the box as the combination of its columns `C eᵢ rᵢ`
    have hsum : toRealMat C *ᵥ e = ∑ i, β i • (toRealMat C *ᵥ ub i) := by
      have he' : e = ∑ i, β i • ub i := by
        funext l
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ub]
        rw [Finset.sum_eq_single l (fun i _ hi => by rw [if_neg (Ne.symm hi), mul_zero])
          (by simp), if_pos rfl]
        simp only [β]
        split_ifs with h0
        · have := he l; rw [h0] at this; simp only [zero_mul]
          exact abs_nonpos_iff.mp this
        · field_simp
      rw [he', Matrix.mulVec_sum]
      simp only [Matrix.mulVec_smul]
    rw [hsum, ← List.ofFn_eq_map]
    exact LinearSys.aux_sum_smul_mem_genSet _ hβ
  -- the image's spans, then the center and the box
  obtain ⟨b', hb', hbb⟩ := LinearSys.aux_approx hB hbe
  refine ⟨y' + b', ?_, (toRealMat C *ᵥ toRealVec T.c - toRealVec cm.1)
      + (toRealMat C *ᵥ y - y') + (toRealMat C *ᵥ e - b'), fun i => ?_, ?_⟩
  · unfold LinearSys.step_verifyZonoMapFloat
    dsimp only
    rw [List.map_append, List.map_append]
    exact LinearSys.aux_genAt_append hb' _ _ _ hy'
    -- within the summed half-widths
  · unfold LinearSys.step_verifyZonoMapFloat
    dsimp only
    simp only [Interval.materialise_eq, Interval.point, Pi.add_apply, Pi.sub_apply]
    have h0 := LinearSys.aux_mulVec C T.c i
    have hf := LinearSys.aux_le_foldl (fun x : Vec 𝕋 q × Vec 𝕋 q => x.2 i) (gm ++ bm) zero
    rw [toReal_zero, zero_add, List.map_append, List.sum_append] at hf
    have ha := add_le_addUp (cm.2 i) ((gm ++ bm).foldl (fun acc x => addUp acc (x.2 i)) zero)
    have := abs_add_le ((toRealMat C *ᵥ toRealVec T.c) i - toRealVec cm.1 i
      + ((toRealMat C *ᵥ y) i - y' i)) ((toRealMat C *ᵥ e) i - b' i)
    have := abs_add_le ((toRealMat C *ᵥ toRealVec T.c) i - toRealVec cm.1 i)
      ((toRealMat C *ᵥ y) i - y' i)
    simp only [toRealVec] at *
    linarith [hyy i, hbb i]
  · unfold LinearSys.step_verifyZonoMapFloat
    dsimp only
    rw [Matrix.mulVec_add, Matrix.mulVec_add]
    abel

omit [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] in
/-- A row sum of a matrix is at most its norm. -/
private theorem LinearSys.aux_rowSum_le_norm (N : Mat ℝ n n) (i : Fin n) : -- --- CONCL ---
    ∑ k, |N i k| ≤ ‖N‖ := by -- --- PROOF ---
  rw [Matrix.linfty_opNorm_def]
  have h : (∑ k, ‖N i k‖₊) ≤ Finset.univ.sup fun i => ∑ k, ‖N i k‖₊ :=
    Finset.le_sup (f := fun i => ∑ k, ‖N i k‖₊) (Finset.mem_univ i)
  have h' := NNReal.coe_le_coe.mpr h
  rw [NNReal.coe_sum] at h'
  simpa [coe_nnnorm, Real.norm_eq_abs] using h'

omit [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] in
/-- `|xₖ| ≤ h sₖ` and `‖S⁻¹ M S‖ ≤ a` give `|(M x)ᵢ| ≤ a h sᵢ`. -/
private theorem LinearSys.aux_scaled {s : Vec ℝ n} (hs : ∀ i, 0 < s i) {M : Mat ℝ n n} {a h : ℝ}
    (hM : ‖Real.MatExp.scaleConj s M‖ ≤ a) (hh : 0 ≤ h) {x : Vec ℝ n}
    (hx : ∀ k, |x k| ≤ h * s k) (i : Fin n) : -- --- CONCL ---
    |(M *ᵥ x) i| ≤ a * h * s i := by -- --- PROOF ---
  have happ : ∀ k, Real.MatExp.scaleConj s M i k = M i k * s k / s i := fun k => by
    simp [Real.MatExp.scaleConj, Matrix.mul_diagonal, Matrix.diagonal_mul]; ring
  have hrow := LinearSys.aux_rowSum_le_norm (Real.MatExp.scaleConj s M) i
  have hsi := hs i
  calc |(M *ᵥ x) i| = |∑ k, M i k * x k| := rfl
    _ ≤ ∑ k, |M i k| * |x k| := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq ?_)
        exact Finset.sum_congr rfl fun k _ => abs_mul _ _
    _ ≤ ∑ k, |M i k| * (h * s k) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hx k) (abs_nonneg _)
    _ = (∑ k, |Real.MatExp.scaleConj s M i k|) * h * s i := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [happ, abs_div, abs_mul, abs_of_pos (hs k), abs_of_pos hsi]
        field_simp
    _ ≤ a * h * s i := by
        have := le_trans hrow hM
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hh) hsi.le

/-- The float scaled norm of `M` bounds the balanced norm of a matrix below `|M|`. -/
private theorem LinearSys.aux_norm {s : Vec 𝕋 n} (hs : ∀ i, 0 < toReal (s i)) (M : Mat 𝕋 n n)
    {X : Mat ℝ n n} (hX : ∀ j k, |X j k| ≤ |toReal (M j k)|) : -- --- CONCL ---
    ‖Real.MatExp.scaleConj (toRealVec s) X‖
      ≤ toReal (LinearSys.step_verifyScaledNormFloat s M) := by -- --- PROOF ---
  set f : Fin n → 𝕋 := fun j => sumUp fun k => divUp (mulUp (absolute (M j k)) (s k)) (s j)
    with hf
  have hnn : 0 ≤ toReal (LinearSys.step_verifyScaledNormFloat s M) := by
    unfold LinearSys.step_verifyScaledNormFloat; rw [toReal_maximum, toReal_zero]
    exact le_max_left _ _
  refine Real.MatExp.norm_le_of_sum_abs_le _ hnn fun j => ?_
  -- each row sum of the balanced `X` within the float row sum
  have hrow : ∑ k, |Real.MatExp.scaleConj (toRealVec s) X j k| ≤ toReal (f j) := by
    refine le_trans (Finset.sum_le_sum fun k _ => ?_) (sum_le_sumUp _)
    have hsj := hs j
    have hsk := hs k
    have happ : Real.MatExp.scaleConj (toRealVec s) X j k
        = X j k * toReal (s k) / toReal (s j) := by
      simp [Real.MatExp.scaleConj, Matrix.mul_diagonal, Matrix.diagonal_mul, toRealVec]; ring
    rw [happ, abs_div, abs_mul, abs_of_pos hsk, abs_of_pos hsj]
    have h1 := mul_le_mulUp (absolute (M j k)) (s k)
    rw [toReal_absolute] at h1
    refine le_trans (div_le_div_of_nonneg_right ?_ hsj.le) (div_le_divUp _ _ hsj)
    exact le_trans (mul_le_mul_of_nonneg_right (hX j k) hsk.le) h1
  refine le_trans hrow (le_trans (le_maximumOver f j) ?_)
  unfold LinearSys.step_verifyScaledNormFloat; rw [toReal_maximum]; exact le_max_right _ _

/-- `|xᵢ| ≤ vᵢ` gives `|xᵢ| ≤ ν sᵢ` for `ν = max(0, maxᵢ vᵢ/sᵢ)` rounded up. -/
private theorem LinearSys.aux_scaledVec {s : Vec 𝕋 n} (hs : ∀ i, 0 < toReal (s i)) (v : Vec 𝕋 n)
    {x : Vec ℝ n} (hx : ∀ i, |x i| ≤ toReal (v i)) (i : Fin n) : -- --- CONCL ---
    |x i| ≤ toReal (LinearSys.step_verifyScaledVecFloat s v) * toReal (s i) := by -- --- PROOF ---
  have hsi := hs i
  have h1 : toReal (v i) / toReal (s i) ≤ toReal (LinearSys.step_verifyScaledVecFloat s v) := by
    refine le_trans (div_le_divUp _ _ hsi) (le_trans (le_maximumOver (fun i => divUp (v i) (s i))
      i) ?_)
    unfold LinearSys.step_verifyScaledVecFloat; rw [toReal_maximum]; exact le_max_right _ _
  rw [div_le_iff₀ hsi] at h1
  exact le_trans (hx i) h1

/-- The float scaled vector norm is nonnegative. -/
private theorem LinearSys.aux_scaledVec_nonneg (s v : Vec 𝕋 n) :
    0 ≤ toReal (LinearSys.step_verifyScaledVecFloat s v) := by
  unfold LinearSys.step_verifyScaledVecFloat; rw [toReal_maximum, toReal_zero]
  exact le_max_left _ _

/-- The float scaled norm is nonnegative. -/
private theorem LinearSys.aux_norm_nonneg (s : Vec 𝕋 n) (M : Mat 𝕋 n n) :
    0 ≤ toReal (LinearSys.step_verifyScaledNormFloat s M) := by
  unfold LinearSys.step_verifyScaledNormFloat; rw [toReal_maximum, toReal_zero]
  exact le_max_left _ _

/-- The real product `M x` lies in the box of the product of the points, entry by entry. -/
private theorem LinearSys.aux_mulVec_mem (M : Mat 𝕋 q n) (x : Vec 𝕋 n)
    (l : Fin q) : -- --- CONCL ---
    toReal ((Interval.matMul (Interval.point M) (Interval.point fun l (_ : Fin 1) => x l)).inf l 0)
      ≤ (toRealMat M *ᵥ toRealVec x) l ∧
    (toRealMat M *ᵥ toRealVec x) l
      ≤ toReal ((Interval.matMul (Interval.point M) (Interval.point fun l (_ : Fin 1) => x l)).sup
        l 0) := by -- --- PROOF ---
  set X : Mat 𝕋 n 1 := fun l _ => x l with hX
  have hmem := Interval.matMul_outer (Interval.point M) (Interval.point X)
    (Interval.mem_point M) (Interval.mem_point X)
  have h := (Interval.mem_mat_iff.mp hmem) l 0
  simp only [realImage_mat] at h
  have he : (toRealMat M * toRealMat X) l 0 = (toRealMat M *ᵥ toRealVec x) l := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, toRealMat, toRealVec, hX]
  rw [he] at h
  exact h

/-- The magnitude of the carried zonotope bounds its points. -/
private theorem LinearSys.aux_mag (st : LinearSys.VerifyZonoState 𝕋 n m) {b : Fin m → ℝ}
    (hb : ∀ j, |b j| ≤ 1) (l : Fin n) : -- --- CONCL ---
    |(toRealVec st.c + toRealMat st.G *ᵥ b) l| ≤ toReal (LinearSys.step_verifyZonoMagFloat st l)
      := by -- --- PROOF ---
  simp only [LinearSys.step_verifyZonoMagFloat, Interval.materialise_eq, Interval.point]
  have h1 := add_le_addUp (absolute (st.c l)) (sumUp fun j => absolute (st.G l j))
  have h2 := sum_le_sumUp fun j => absolute (st.G l j)
  rw [toReal_absolute] at h1
  have h3 : |(toRealMat st.G *ᵥ b) l| ≤ ∑ j, toReal (absolute (st.G l j)) := by
    rw [show (toRealMat st.G *ᵥ b) l = ∑ j, toRealMat st.G l j * b j from rfl]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, toReal_absolute]
    exact le_trans (mul_le_mul_of_nonneg_left (hb j) (abs_nonneg _)) (by simp [toRealMat])
  have := abs_add_le (toRealVec st.c l) ((toRealMat st.G *ᵥ b) l)
  simp only [Pi.add_apply, toRealVec] at *
  linarith

/-- `‖S⁻¹ e^{AΔt} S‖ ≤ ‖S⁻¹ D S‖ + r` rounded up. -/
private theorem LinearSys.aux_nE {s : Vec 𝕋 n} (hs : ∀ i, 0 < toReal (s i)) {E : Mat ℝ n n}
    {D : Mat 𝕋 n n} {r : 𝕋}
    (hD : ‖Real.MatExp.scaleConj (toRealVec s) (E - toRealMat D)‖ ≤ toReal r) : -- --- CONCL ---
    ‖Real.MatExp.scaleConj (toRealVec s) E‖
      ≤ toReal (addUp (LinearSys.step_verifyScaledNormFloat s D) r) := by -- --- PROOF ---
  have hsplit : Real.MatExp.scaleConj (toRealVec s) E = Real.MatExp.scaleConj (toRealVec s)
      (toRealMat D) + Real.MatExp.scaleConj (toRealVec s) (E - toRealMat D) := by
    simp only [Real.MatExp.scaleConj, Matrix.mul_sub, Matrix.sub_mul]; abel
  rw [hsplit]
  refine le_trans (norm_add_le _ _) (le_trans (add_le_add (LinearSys.aux_norm hs D
    fun j k => le_rfl) hD) (add_le_addUp _ _))

set_option maxHeartbeats 1000000 in -- the carry is unfolded with its `let`s
/-- The carried zonotope: its residual against `e^{AΔt} z + w` and the invariant's first two parts
at `t + Δt`. -/
private theorem LinearSys.aux_carry {s : Vec 𝕋 n} (hs : ∀ i, 0 < toReal (s i)) {E : Mat ℝ n n}
    {D : Mat 𝕋 n n} {r : 𝕋}
    (hD : ‖Real.MatExp.scaleConj (toRealVec s) (E - toRealMat D)‖ ≤ toReal r)
    {w : Interval (Mat 𝕋 n 1)} {wr : Vec ℝ n}
    (hw : ∀ l, toReal (w.inf l 0) ≤ wr l ∧ wr l ≤ toReal (w.sup l 0))
    (st : LinearSys.VerifyZonoState 𝕋 n m) (hh : 0 ≤ toReal st.h)
    (hφ : 0 ≤ toReal st.φ) : -- --- CONCL ---
    let st' := LinearSys.step_verifyZonoCarryFloat s D r w st
    0 ≤ toReal st'.h ∧ 0 ≤ toReal st'.φ ∧ st'.P = st.P ∧ st'.b = st.b ∧ st'.ρ = st.ρ ∧
    (∀ b : Fin m → ℝ, (∀ j, |b j| ≤ 1) → ∀ ε : Vec ℝ n, (∀ k, |ε k| ≤ toReal st.h * toReal (s k)) →
      ∀ i, |(E *ᵥ (toRealVec st.c + toRealMat st.G *ᵥ b + ε) + wr
        - (toRealVec st'.c + toRealMat st'.G *ᵥ b)) i| ≤ toReal st'.h * toReal (s i)) ∧
    (∀ X : Mat ℝ n n, (∀ a : ℝ, 0 ≤ a → ∀ x : Vec ℝ n, (∀ k, |x k| ≤ a * toReal (s k)) → ∀ i,
      |((X - toRealMat st.Φ) *ᵥ x) i| ≤ toReal st.φ * a * toReal (s i)) →
      ∀ a : ℝ, 0 ≤ a → ∀ x : Vec ℝ n, (∀ k, |x k| ≤ a * toReal (s k)) → ∀ i,
      |((E * X - toRealMat st'.Φ) *ᵥ x) i| ≤ toReal st'.φ * a * toReal (s i)) := by -- --- PROOF ---
  intro st'
  have hsr : ∀ i, 0 < toRealVec s i := hs
  have hr0 : 0 ≤ toReal r := le_trans (norm_nonneg _) hD
  have hnE := LinearSys.aux_nE hs hD
  set nE := addUp (LinearSys.step_verifyScaledNormFloat s D) r with hnEdef
  have hnE0 : 0 ≤ toReal nE := le_trans (norm_nonneg _) hnE
  set v := LinearSys.step_verifyZonoMagFloat st with hv
  set wm := LinearSys.step_verifyMidFloat
    (⟨fun l => w.inf l 0, fun l => w.sup l 0⟩ : Interval (Vec 𝕋 n)) with hwm
  set Dc := Interval.matMul (Interval.point D) (Interval.point fun l (_ : Fin 1) => st.c l)
  set c' : Interval (Vec 𝕋 n) := (⟨fun l => addDown (Dc.inf l 0) (wm.1 l),
    fun l => addUp (Dc.sup l 0) (wm.1 l)⟩ : Interval (Vec 𝕋 n)).materialise with hc'
  set G' := (Interval.matMul (Interval.point D) (Interval.point st.G)).materialiseMat with hG'
  set gapv : Vec 𝕋 n := fun l => addUp (addUp (subUp (c'.sup l) (c'.inf l))
    (sumUp fun j => subUp (G'.sup l j) (G'.inf l j))) (wm.2 l) with hgapv
  set gap := LinearSys.step_verifyScaledVecFloat s gapv with hgap
  set Φ' := (Interval.matMul (Interval.point D) (Interval.point st.Φ)).materialiseMat with hΦ'
  set sv := LinearSys.step_verifyScaledVecFloat s v with hsv                -- ≥ ‖S⁻¹ |z|‖
  set nΦ := LinearSys.step_verifyScaledNormFloat s st.Φ with hnΦ
  set nW := LinearSys.step_verifyScaledNormFloat s fun j l => subUp (Φ'.sup j l) (Φ'.inf j l)
    with hnW                                                               -- ≥ the width of D Φ
  set h₁ := addUp (mulUp nE st.h) (mulUp r sv) with hh₁
  set φ₁ := addUp (mulUp nE st.φ) (mulUp r nΦ) with hφ₁
  have hst'c : st'.c = c'.sup := rfl
  have hst'G : st'.G = G'.sup := rfl
  have hst'h : st'.h = addUp h₁ gap := rfl
  have hst'Φ : st'.Φ = Φ'.sup := rfl
  have hst'φ : st'.φ = addUp φ₁ nW := rfl
  have hsv0 := LinearSys.aux_scaledVec_nonneg s v
  have hgap0 := LinearSys.aux_scaledVec_nonneg s gapv
  have hnΦ0 := LinearSys.aux_norm_nonneg s st.Φ
  have hnW0 := LinearSys.aux_norm_nonneg s fun j l => subUp (Φ'.sup j l) (Φ'.inf j l)
  -- the error bounds are nonnegative
  have hh' : 0 ≤ toReal st'.h := by
    rw [hst'h]
    have a := mul_le_mulUp nE st.h
    have b := mul_le_mulUp r sv
    have c := add_le_addUp (mulUp nE st.h) (mulUp r sv)
    have d := add_le_addUp h₁ gap
    nlinarith [mul_nonneg hnE0 hh, mul_nonneg hr0 hsv0]
  have hφ' : 0 ≤ toReal st'.φ := by
    rw [hst'φ]
    have a := mul_le_mulUp nE st.φ
    have b := mul_le_mulUp r nΦ
    have c := add_le_addUp (mulUp nE st.φ) (mulUp r nΦ)
    have d := add_le_addUp φ₁ nW
    nlinarith [mul_nonneg hnE0 hφ, mul_nonneg hr0 hnΦ0]
  refine ⟨hh', hφ', rfl, rfl, rfl, fun b hb ε hε i => ?_, fun X hX a ha x hx i => ?_⟩
  · -- `(E − D) z + E ε + (w − w̃) + (D c + w̃ − c') + (D G − G') b`
    set z := toRealVec st.c + toRealMat st.G *ᵥ b with hz
    have hzv : ∀ k, |z k| ≤ toReal sv * toReal (s k) :=
      LinearSys.aux_scaledVec hs v (LinearSys.aux_mag st hb)
    have h1 := LinearSys.aux_scaled hsr hD hsv0 hzv i
    have h2 := LinearSys.aux_scaled hsr hnE hh hε i
    -- the widths, entry by entry
    have hgw : ∀ l, |(wr - toRealVec wm.1) l + (toRealMat D *ᵥ toRealVec st.c + toRealVec wm.1
        - toRealVec c'.sup) l + ((toRealMat D * toRealMat st.G - toRealMat G'.sup) *ᵥ b) l|
        ≤ toReal (gapv l) := by
      intro l
      have hm := LinearSys.aux_mid (I := ⟨fun l => w.inf l 0, fun l => w.sup l 0⟩) (x := wr)
        (fun l => hw l) l
      obtain ⟨hdc1, hdc2⟩ := LinearSys.aux_mulVec_mem D st.c l
      have hcl : toReal (c'.inf l) = toReal (addDown (Dc.inf l 0) (wm.1 l)) := by
        rw [hc', Interval.materialise_eq]
      have hcu : toReal (c'.sup l) = toReal (addUp (Dc.sup l 0) (wm.1 l)) := by
        rw [hc', Interval.materialise_eq]
      have ad := addDown_le_add (Dc.inf l 0) (wm.1 l)
      have au := add_le_addUp (Dc.sup l 0) (wm.1 l)
      have hsc := sub_le_subUp (c'.sup l) (c'.inf l)
      -- `D G` in its box, then its residual along `b`
      have hGm : toRealMat D * toRealMat st.G ∈ G'.toSet := by
        rw [hG', Interval.materialiseMat_eq]
        exact Interval.matMul_outer _ _ (Interval.mem_point D) (Interval.mem_point st.G)
      have hGb : |((toRealMat D * toRealMat st.G - toRealMat G'.sup) *ᵥ b) l|
          ≤ toReal (sumUp fun j => subUp (G'.sup l j) (G'.inf l j)) := by
        rw [show ((toRealMat D * toRealMat st.G - toRealMat G'.sup) *ᵥ b) l = ∑ j,
          (toRealMat D * toRealMat st.G - toRealMat G'.sup) l j * b j from rfl]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans (Finset.sum_le_sum fun j _ => ?_)
          (sum_le_sumUp _))
        obtain ⟨g1, g2⟩ := (Interval.mem_mat_iff.mp hGm) l j
        have := sub_le_subUp (G'.sup l j) (G'.inf l j)
        rw [abs_mul]
        refine le_trans (mul_le_mul_of_nonneg_left (hb j) (abs_nonneg _)) ?_
        rw [mul_one, Matrix.sub_apply, abs_le]
        simp only [toRealMat]
        constructor <;> linarith
      -- the center's residual within the widths of `c'`
      have e1 := add_le_addUp (addUp (subUp (c'.sup l) (c'.inf l))
        (sumUp fun j => subUp (G'.sup l j) (G'.inf l j))) (wm.2 l)
      have e2 := add_le_addUp (subUp (c'.sup l) (c'.inf l))
        (sumUp fun j => subUp (G'.sup l j) (G'.inf l j))
      have hdc : |(toRealMat D *ᵥ toRealVec st.c + toRealVec wm.1 - toRealVec c'.sup) l|
          ≤ toReal (subUp (c'.sup l) (c'.inf l)) := by
        simp only [Pi.add_apply, Pi.sub_apply, toRealVec]
        rw [abs_le]; constructor <;> linarith
      simp only [hgapv]
      have := abs_add_le ((wr - toRealVec wm.1) l + (toRealMat D *ᵥ toRealVec st.c
        + toRealVec wm.1 - toRealVec c'.sup) l)
        (((toRealMat D * toRealMat st.G - toRealMat G'.sup) *ᵥ b) l)
      have := abs_add_le ((wr - toRealVec wm.1) l) ((toRealMat D *ᵥ toRealVec st.c
        + toRealVec wm.1 - toRealVec c'.sup) l)
      have hm' : |(wr - toRealVec wm.1) l| ≤ toReal (wm.2 l) := hm
      linarith
    -- the three parts of the residual
    have h3 := LinearSys.aux_scaledVec hs gapv hgw i
    have hsplit : E *ᵥ (z + ε) + wr - (toRealVec st'.c + toRealMat st'.G *ᵥ b)
        = (E - toRealMat D) *ᵥ z + E *ᵥ ε + ((wr - toRealVec wm.1) + (toRealMat D *ᵥ toRealVec st.c
          + toRealVec wm.1 - toRealVec c'.sup) + (toRealMat D * toRealMat st.G
          - toRealMat G'.sup) *ᵥ b) := by
      rw [hst'c, hst'G, hz, Matrix.sub_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add]
      abel
    rw [hsplit]
    have := abs_add_le (((E - toRealMat D) *ᵥ z + E *ᵥ ε) i) (((wr - toRealVec wm.1)
      + (toRealMat D *ᵥ toRealVec st.c + toRealVec wm.1 - toRealVec c'.sup)
      + (toRealMat D * toRealMat st.G - toRealMat G'.sup) *ᵥ b) i)
    have := abs_add_le (((E - toRealMat D) *ᵥ z) i) ((E *ᵥ ε) i)
    simp only [Pi.add_apply] at *
    -- the scaled bound against `h'` rounded up
    rw [hst'h]
    have a := mul_le_mulUp nE st.h
    have b' := mul_le_mulUp r sv
    have c := add_le_addUp (mulUp nE st.h) (mulUp r sv)
    have d := add_le_addUp h₁ gap
    have hsi := hs i
    have hsum : toReal nE * toReal st.h + toReal r * toReal sv
        + toReal gap ≤ toReal (addUp h₁ gap) := by linarith
    have key := mul_le_mul_of_nonneg_right hsum hsi.le
    rw [add_mul, add_mul] at key
    have e1 : toRealVec s i = toReal (s i) := rfl
    rw [e1] at h1 h2
    linarith
  · -- `E (X − Φ) + (E − D) Φ + (D Φ − Φ')`
    have hsplit : (E * X - toRealMat st'.Φ) *ᵥ x = E *ᵥ ((X - toRealMat st.Φ) *ᵥ x)
        + (E - toRealMat D) *ᵥ (toRealMat st.Φ *ᵥ x)
        + (toRealMat D * toRealMat st.Φ - toRealMat Φ'.sup) *ᵥ x := by
      have hm : E * X - toRealMat Φ'.sup = E * (X - toRealMat st.Φ)
          + (E - toRealMat D) * toRealMat st.Φ + (toRealMat D * toRealMat st.Φ - toRealMat Φ'.sup)
          := by noncomm_ring
      rw [hst'Φ, hm, Matrix.add_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec]
    -- the three parts, each in the scales
    have hXx := hX a ha x hx
    have hφa : 0 ≤ toReal st.φ * a := mul_nonneg hφ ha
    have h1 := LinearSys.aux_scaled hsr hnE hφa (fun k => hXx k) i
    have hΦx := LinearSys.aux_scaled hsr (LinearSys.aux_norm hs st.Φ (X := toRealMat st.Φ)
      fun j k => le_rfl) ha hx
    have hna := mul_nonneg hnΦ0 ha
    have h2 := LinearSys.aux_scaled hsr hD hna (fun k => hΦx k) i
    have hPm : toRealMat D * toRealMat st.Φ ∈ Φ'.toSet := by
      rw [hΦ', Interval.materialiseMat_eq]
      exact Interval.matMul_outer _ _ (Interval.mem_point D) (Interval.mem_point st.Φ)
    have h3 := LinearSys.aux_scaled hsr (LinearSys.aux_norm hs (fun j l => subUp (Φ'.sup j l)
      (Φ'.inf j l)) (X := toRealMat D * toRealMat st.Φ - toRealMat Φ'.sup) fun j k => by
        obtain ⟨g1, g2⟩ := (Interval.mem_mat_iff.mp hPm) j k
        have := sub_le_subUp (Φ'.sup j k) (Φ'.inf j k)
        rw [Matrix.sub_apply]
        refine le_trans ?_ (le_abs_self _)
        simp only [toRealMat] at g1 g2 ⊢
        rw [abs_le]; constructor <;> linarith) ha hx i
    -- summed, against `φ'` rounded up
    rw [hsplit]
    have := abs_add_le ((E *ᵥ ((X - toRealMat st.Φ) *ᵥ x) + (E - toRealMat D) *ᵥ
      (toRealMat st.Φ *ᵥ x)) i) (((toRealMat D * toRealMat st.Φ - toRealMat Φ'.sup) *ᵥ x) i)
    have := abs_add_le ((E *ᵥ ((X - toRealMat st.Φ) *ᵥ x)) i)
      (((E - toRealMat D) *ᵥ (toRealMat st.Φ *ᵥ x)) i)
    simp only [Pi.add_apply] at *
    rw [hst'φ]
    have a1 := mul_le_mulUp nE st.φ
    have b1 := mul_le_mulUp r nΦ
    have c1 := add_le_addUp (mulUp nE st.φ) (mulUp r nΦ)
    have d1 := add_le_addUp φ₁ nW
    have hsi := (hs i).le
    have hai := mul_nonneg ha hsi
    have hsum : toReal nE * toReal st.φ + toReal r * toReal nΦ + toReal nW
        ≤ toReal (addUp φ₁ nW) := by linarith
    have key := mul_le_mul_of_nonneg_right hsum hai
    rw [add_mul, add_mul] at key
    have e1 : toRealVec s i = toReal (s i) := rfl
    rw [e1] at h1 h2 h3
    -- regrouped as `(·) a sᵢ`
    have k1 : toReal nE * (toReal st.φ * a) * toReal (s i)
        = toReal nE * toReal st.φ * (a * toReal (s i)) := by ring
    have k2 : toReal r * (toReal nΦ * a) * toReal (s i)
        = toReal r * toReal nΦ * (a * toReal (s i)) := by
      ring
    have k3 : toReal nW * a * toReal (s i) = toReal nW * (a * toReal (s i)) := by ring
    have k4 : toReal (addUp φ₁ nW) * a * toReal (s i)
        = toReal (addUp φ₁ nW) * (a * toReal (s i)) := by ring
    rw [k1] at h1
    rw [k2] at h2
    rw [k3] at h3
    rw [k4]
    linarith

set_option maxHeartbeats 1000000 in -- the local errors are unfolded with their `let`s
/-- The carried errors split as `e^{AΔt} ε + δ`: the zonotope's `δ = (e^{AΔt} − D) z + widths`
within the first local error, `Φ`'s `Δ = (e^{AΔt} − D) Φ + width` within the second. -/
private theorem LinearSys.aux_local {s : Vec 𝕋 n} (hs : ∀ i, 0 < toReal (s i)) {E : Mat ℝ n n}
    {D : Mat 𝕋 n n} {r : 𝕋}
    (hD : ‖Real.MatExp.scaleConj (toRealVec s) (E - toRealMat D)‖ ≤ toReal r)
    {w : Interval (Mat 𝕋 n 1)} {wr : Vec ℝ n}
    (hw : ∀ l, toReal (w.inf l 0) ≤ wr l ∧ wr l ≤ toReal (w.sup l 0))
    (st : LinearSys.VerifyZonoState 𝕋 n m) : -- --- CONCL ---
    let st' := LinearSys.step_verifyZonoCarryFloat s D r w st
    let loc := LinearSys.step_verifyZonoLocalFloat s D r w st
    0 ≤ toReal loc.1 ∧ 0 ≤ toReal loc.2 ∧
    (∀ b : Fin m → ℝ, (∀ j, |b j| ≤ 1) → ∃ δ : Vec ℝ n,
      (∀ i, |δ i| ≤ toReal loc.1 * 1 * toReal (s i)) ∧ ∀ ε : Vec ℝ n,
        E *ᵥ (toRealVec st.c + toRealMat st.G *ᵥ b + ε) + wr
          - (toRealVec st'.c + toRealMat st'.G *ᵥ b) = E *ᵥ ε + δ) ∧
    (∀ X : Mat ℝ n n, ∀ a : ℝ, 0 ≤ a → ∀ x : Vec ℝ n, (∀ k, |x k| ≤ a * toReal (s k)) →
      ∃ δ : Vec ℝ n, (∀ i, |δ i| ≤ toReal loc.2 * a * toReal (s i)) ∧
        (E * X - toRealMat st'.Φ) *ᵥ x
          = E *ᵥ ((X - toRealMat st.Φ) *ᵥ x) + δ) := by -- --- PROOF ---
  intro st' loc
  have hsr : ∀ i, 0 < toRealVec s i := hs
  have hr0 : 0 ≤ toReal r := le_trans (norm_nonneg _) hD
  -- the parts of the local errors, as the step computes them
  set v := LinearSys.step_verifyZonoMagFloat st with hv
  set wm := LinearSys.step_verifyMidFloat
    (⟨fun l => w.inf l 0, fun l => w.sup l 0⟩ : Interval (Vec 𝕋 n)) with hwm
  set Dc := Interval.matMul (Interval.point D) (Interval.point fun l (_ : Fin 1) => st.c l)
  set c' : Interval (Vec 𝕋 n) := (⟨fun l => addDown (Dc.inf l 0) (wm.1 l),
    fun l => addUp (Dc.sup l 0) (wm.1 l)⟩ : Interval (Vec 𝕋 n)).materialise with hc'
  set G' := (Interval.matMul (Interval.point D) (Interval.point st.G)).materialiseMat with hG'
  set gapv : Vec 𝕋 n := fun l => addUp (addUp (subUp (c'.sup l) (c'.inf l))
    (sumUp fun j => subUp (G'.sup l j) (G'.inf l j))) (wm.2 l) with hgapv
  set gap := LinearSys.step_verifyScaledVecFloat s gapv with hgap
  set Φ' := (Interval.matMul (Interval.point D) (Interval.point st.Φ)).materialiseMat with hΦ'
  set sv := LinearSys.step_verifyScaledVecFloat s v with hsv
  set nΦ := LinearSys.step_verifyScaledNormFloat s st.Φ with hnΦ
  set nW := LinearSys.step_verifyScaledNormFloat s fun j l => subUp (Φ'.sup j l) (Φ'.inf j l)
    with hnW
  have hl1 : loc.1 = addUp (mulUp r sv) gap := rfl
  have hl2 : loc.2 = addUp (mulUp r nΦ) nW := rfl
  have hst'c : st'.c = c'.sup := rfl
  have hst'G : st'.G = G'.sup := rfl
  have hst'Φ : st'.Φ = Φ'.sup := rfl
  -- the local errors bound their parts
  have hsv0 := LinearSys.aux_scaledVec_nonneg s v
  have hgap0 := LinearSys.aux_scaledVec_nonneg s gapv
  have hnΦ0 := LinearSys.aux_norm_nonneg s st.Φ
  have hnW0 := LinearSys.aux_norm_nonneg s fun j l => subUp (Φ'.sup j l) (Φ'.inf j l)
  have hloc1 : toReal r * toReal sv + toReal gap ≤ toReal loc.1 := by
    rw [hl1]
    have := add_le_addUp (mulUp r sv) gap
    have := mul_le_mulUp r sv
    linarith
  have hloc2 : toReal r * toReal nΦ + toReal nW ≤ toReal loc.2 := by
    rw [hl2]
    have := add_le_addUp (mulUp r nΦ) nW
    have := mul_le_mulUp r nΦ
    linarith
  -- both local errors are nonnegative; the zonotope's residual, then `Φ`'s
  refine ⟨by nlinarith [mul_nonneg hr0 hsv0], by nlinarith [mul_nonneg hr0 hnΦ0],
    fun b hb => ?_, fun X a ha x hx => ?_⟩
  · set z := toRealVec st.c + toRealMat st.G *ᵥ b with hz
    have hzv : ∀ k, |z k| ≤ toReal sv * toReal (s k) :=
      LinearSys.aux_scaledVec hs v (LinearSys.aux_mag st hb)
    set gv : Vec ℝ n := (wr - toRealVec wm.1) + (toRealMat D *ᵥ toRealVec st.c + toRealVec wm.1
      - toRealVec c'.sup) + (toRealMat D * toRealMat st.G - toRealMat G'.sup) *ᵥ b with hgv
    -- the gap: the half-width of `w`, the roundings of `D c + w` and of `D G`
    have hgw : ∀ l, |gv l| ≤ toReal (gapv l) := by
      intro l
      have hm := LinearSys.aux_mid (I := ⟨fun l => w.inf l 0, fun l => w.sup l 0⟩) (x := wr)
        (fun l => hw l) l
      obtain ⟨hdc1, hdc2⟩ := LinearSys.aux_mulVec_mem D st.c l
      have hcl : toReal (c'.inf l) = toReal (addDown (Dc.inf l 0) (wm.1 l)) := by
        rw [hc', Interval.materialise_eq]
      have hcu : toReal (c'.sup l) = toReal (addUp (Dc.sup l 0) (wm.1 l)) := by
        rw [hc', Interval.materialise_eq]
      have ad := addDown_le_add (Dc.inf l 0) (wm.1 l)
      have au := add_le_addUp (Dc.sup l 0) (wm.1 l)
      have hsc := sub_le_subUp (c'.sup l) (c'.inf l)
      -- the rounding of `D G`, summed over the coefficients
      have hGm : toRealMat D * toRealMat st.G ∈ G'.toSet := by
        rw [hG', Interval.materialiseMat_eq]
        exact Interval.matMul_outer _ _ (Interval.mem_point D) (Interval.mem_point st.G)
      have hGb : |((toRealMat D * toRealMat st.G - toRealMat G'.sup) *ᵥ b) l|
          ≤ toReal (sumUp fun j => subUp (G'.sup l j) (G'.inf l j)) := by
        rw [show ((toRealMat D * toRealMat st.G - toRealMat G'.sup) *ᵥ b) l = ∑ j,
          (toRealMat D * toRealMat st.G - toRealMat G'.sup) l j * b j from rfl]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans (Finset.sum_le_sum fun j _ => ?_)
          (sum_le_sumUp _))
        obtain ⟨g1, g2⟩ := (Interval.mem_mat_iff.mp hGm) l j
        have := sub_le_subUp (G'.sup l j) (G'.inf l j)
        rw [abs_mul]
        refine le_trans (mul_le_mul_of_nonneg_left (hb j) (abs_nonneg _)) ?_
        rw [mul_one, Matrix.sub_apply, abs_le]
        simp only [toRealMat]
        constructor <;> linarith
      -- the three widths summed, rounded up
      have e1 := add_le_addUp (addUp (subUp (c'.sup l) (c'.inf l))
        (sumUp fun j => subUp (G'.sup l j) (G'.inf l j))) (wm.2 l)
      have e2 := add_le_addUp (subUp (c'.sup l) (c'.inf l))
        (sumUp fun j => subUp (G'.sup l j) (G'.inf l j))
      have hdc : |(toRealMat D *ᵥ toRealVec st.c + toRealVec wm.1 - toRealVec c'.sup) l|
          ≤ toReal (subUp (c'.sup l) (c'.inf l)) := by
        simp only [Pi.add_apply, Pi.sub_apply, toRealVec]
        rw [abs_le]; constructor <;> linarith
      simp only [hgapv, hgv]
      have := abs_add_le ((wr - toRealVec wm.1) l + (toRealMat D *ᵥ toRealVec st.c
        + toRealVec wm.1 - toRealVec c'.sup) l)
        (((toRealMat D * toRealMat st.G - toRealMat G'.sup) *ᵥ b) l)
      have := abs_add_le ((wr - toRealVec wm.1) l) ((toRealMat D *ᵥ toRealVec st.c
        + toRealVec wm.1 - toRealVec c'.sup) l)
      have hm' : |(wr - toRealVec wm.1) l| ≤ toReal (wm.2 l) := hm
      simp only [Pi.add_apply] at *
      linarith
    -- `δ = (e^{AΔt} − D) z + gap`, within the first local error
    refine ⟨(E - toRealMat D) *ᵥ z + gv, fun i => ?_, fun ε => ?_⟩
    · have h1 := LinearSys.aux_scaled hsr hD hsv0 hzv i
      have h3 := LinearSys.aux_scaledVec hs gapv hgw i
      have := abs_add_le (((E - toRealMat D) *ᵥ z) i) (gv i)
      have e1 : toRealVec s i = toReal (s i) := rfl
      rw [e1] at h1
      simp only [Pi.add_apply]
      have key := mul_le_mul_of_nonneg_right hloc1 (hs i).le
      nlinarith
    · rw [hst'c, hst'G, hgv, hz, Matrix.sub_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.mulVec_add, Matrix.mulVec_add]
      simp only [Matrix.mulVec_add]
      abel
  · -- `E (X − Φ) + (E − D) Φ + (D Φ − Φ')`
    refine ⟨(E - toRealMat D) *ᵥ (toRealMat st.Φ *ᵥ x)
      + (toRealMat D * toRealMat st.Φ - toRealMat Φ'.sup) *ᵥ x, fun i => ?_, ?_⟩
    · have hΦx := LinearSys.aux_scaled hsr (LinearSys.aux_norm hs st.Φ (X := toRealMat st.Φ)
        fun j k => le_rfl) ha hx
      have hna := mul_nonneg hnΦ0 ha
      have h2 := LinearSys.aux_scaled hsr hD hna (fun k => hΦx k) i
      -- the rounding of `D Φ`, within its width
      have hPm : toRealMat D * toRealMat st.Φ ∈ Φ'.toSet := by
        rw [hΦ', Interval.materialiseMat_eq]
        exact Interval.matMul_outer _ _ (Interval.mem_point D) (Interval.mem_point st.Φ)
      have h3 := LinearSys.aux_scaled hsr (LinearSys.aux_norm hs (fun j l => subUp (Φ'.sup j l)
        (Φ'.inf j l)) (X := toRealMat D * toRealMat st.Φ - toRealMat Φ'.sup) fun j k => by
          obtain ⟨g1, g2⟩ := (Interval.mem_mat_iff.mp hPm) j k
          have := sub_le_subUp (Φ'.sup j k) (Φ'.inf j k)
          rw [Matrix.sub_apply]
          refine le_trans ?_ (le_abs_self _)
          simp only [toRealMat] at g1 g2 ⊢
          rw [abs_le]; constructor <;> linarith) ha hx i
      -- both parts within the second local error
      have := abs_add_le (((E - toRealMat D) *ᵥ (toRealMat st.Φ *ᵥ x)) i)
        (((toRealMat D * toRealMat st.Φ - toRealMat Φ'.sup) *ᵥ x) i)
      -- the sum, in the scales
      have e1 : toRealVec s i = toReal (s i) := rfl
      rw [e1] at h2 h3
      simp only [Pi.add_apply]
      have hai := mul_nonneg ha (hs i).le
      have key := mul_le_mul_of_nonneg_right hloc2 hai
      have k2 : toReal r * (toReal nΦ * a) * toReal (s i)
          = toReal r * toReal nΦ * (a * toReal (s i)) := by ring
      have k3 : toReal nW * a * toReal (s i) = toReal nW * (a * toReal (s i)) := by ring
      have k4 : toReal loc.2 * a * toReal (s i) = toReal loc.2 * (a * toReal (s i)) := by ring
      rw [k2] at h2
      rw [k3] at h3
      rw [k4]
      nlinarith
    · have hm : E * X - toRealMat Φ'.sup = E * (X - toRealMat st.Φ)
          + (E - toRealMat D) * toRealMat st.Φ + (toRealMat D * toRealMat st.Φ - toRealMat Φ'.sup)
          := by noncomm_ring
      rw [hst'Φ, hm, Matrix.add_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, add_assoc]

/-- The orders carried by `Φ`: the first order's columns span the generators, within the first
order's widths and the magnitudes of the later orders. -/
private theorem LinearSys.aux_orders (Φ : Mat 𝕋 n n) : -- --- CONCL ---
    ∀ (L : List (Interval (Mat 𝕋 n p))) (X : Fin L.length → Mat ℝ n p),
      (∀ i, X i ∈ (L[i.1]).toSet) → ∀ bb : Fin L.length → Fin p → ℝ, (∀ i c, |bb i c| ≤ 1) →
      let ord := LinearSys.step_verifyZonoOrdersFloat Φ L
      ∃ y ∈ LinearSys.verifyZonoGenSet (ord.1.map toRealVec),
        ∀ l, |((toRealMat Φ *ᵥ ∑ i, X i *ᵥ bb i) - y) l| ≤ toReal (ord.2 l) := by -- --- PROOF ---
  intro L
  cases L with
  | nil =>
    intro X _ bb _
    refine ⟨0, rfl, fun l => ?_⟩
    simp [LinearSys.step_verifyZonoOrdersFloat, toReal_zero]
  | cons X0 L' =>
    intro X hX bb hbb
    dsimp only
    simp only [LinearSys.step_verifyZonoOrdersFloat, List.map_cons]
    set P0 := (Interval.matMul (Interval.point Φ) X0).materialiseMat with hP0
    have hP0m : toRealMat Φ * X 0 ∈ P0.toSet := by
      rw [hP0, Interval.materialiseMat_eq]
      exact Interval.matMul_outer _ _ (Interval.mem_point Φ) (hX 0)
    -- the first order: Σ_c b_c (Φ X₀)_c, against the stored columns
    set col : Fin p → Vec ℝ n := fun j l => toReal (P0.sup l j) with hcol
    refine ⟨∑ j, bb 0 j • col j, ?_, fun l => ?_⟩
    · rw [List.map_ofFn]
      have := LinearSys.aux_sum_smul_mem_genSet col (fun j => hbb 0 j)
      convert this using 2
      congr 1
      funext j
      funext l
      simp [col, toRealVec, Interval.materialise_eq, Interval.point]
    · rw [show (∑ i, X i *ᵥ bb i) = X 0 *ᵥ bb 0 + ∑ i : Fin L'.length, X i.succ *ᵥ bb i.succ
        from Fin.sum_univ_succ (n := L'.length) (fun i => X i *ᵥ bb i), Matrix.mulVec_add]
      have hpt : ∀ f : Vec 𝕋 n, (Interval.point f).sup l = f l := fun _ => rfl
      rw [Interval.materialise_eq, hpt]
      -- the first order's widths
      have h0 : |(toRealMat Φ *ᵥ (X 0 *ᵥ bb 0) - ∑ j, bb 0 j • col j) l|
          ≤ toReal (sumUp fun j => subUp (P0.sup l j) (P0.inf l j)) := by
        have he : (toRealMat Φ *ᵥ (X 0 *ᵥ bb 0) - ∑ j, bb 0 j • col j) l
            = ∑ j, ((toRealMat Φ * X 0) l j - toReal (P0.sup l j)) * bb 0 j := by
          rw [Matrix.mulVec_mulVec]
          simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col,
            Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]
          congr 1
          exact Finset.sum_congr rfl fun j _ => mul_comm _ _
        rw [he]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans (Finset.sum_le_sum fun j _ => ?_)
          (sum_le_sumUp _))
        obtain ⟨g1, g2⟩ := (Interval.mem_mat_iff.mp hP0m) l j
        have := sub_le_subUp (P0.sup l j) (P0.inf l j)
        rw [abs_mul]
        refine le_trans (mul_le_mul_of_nonneg_left (hbb 0 j) (abs_nonneg _)) ?_
        rw [mul_one, abs_le]
        constructor <;> linarith
      -- the later orders: their magnitudes
      have h1 : ∀ i : Fin L'.length, |(toRealMat Φ *ᵥ (X i.succ *ᵥ bb i.succ)) l|
          ≤ toReal (sumUp fun j => ((Interval.matMul (Interval.point Φ) (L'[i.1])).materialiseMat
            ).magnitudeMat l j) := by
        intro i
        have hm : toRealMat Φ * X i.succ ∈ ((Interval.matMul (Interval.point Φ)
            (L'[i.1])).materialiseMat).toSet := by
          rw [Interval.materialiseMat_eq]
          exact Interval.matMul_outer _ _ (Interval.mem_point Φ) (hX i.succ)
        rw [Matrix.mulVec_mulVec, show ((toRealMat Φ * X i.succ) *ᵥ bb i.succ) l
          = ∑ j, (toRealMat Φ * X i.succ) l j * bb i.succ j from rfl]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans (Finset.sum_le_sum fun j _ => ?_)
          (sum_le_sumUp _))
        obtain ⟨g1, g2⟩ := (Interval.mem_mat_iff.mp hm) l j
        rw [abs_mul]
        refine le_trans (mul_le_mul_of_nonneg_left (hbb i.succ j) (abs_nonneg _)) ?_
        rw [mul_one, Interval.magnitudeMat, toReal_maximum, toReal_absolute, toReal_absolute]
        exact abs_le_max_abs_abs g1 g2
      -- summed over the later orders
      have hf := LinearSys.aux_le_foldl (fun X : Interval (Mat 𝕋 n p) =>
        sumUp fun j => X.magnitudeMat l j)
        (L'.map fun X => (Interval.matMul (Interval.point Φ) X).materialiseMat) zero
      rw [toReal_zero, zero_add, List.map_map] at hf
      have hsum : ∑ i : Fin L'.length, |(toRealMat Φ *ᵥ (X i.succ *ᵥ bb i.succ)) l|
          ≤ (L'.map ((fun X : Interval (Mat 𝕋 n p) => toReal (sumUp fun j => X.magnitudeMat l j))
            ∘ fun X => (Interval.matMul (Interval.point Φ) X).materialiseMat)).sum := by
        rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
        exact Finset.sum_le_sum fun i _ => h1 i
      have hrest : |(toRealMat Φ *ᵥ ∑ i : Fin L'.length, X i.succ *ᵥ bb i.succ) l|
          ≤ ∑ i : Fin L'.length, |(toRealMat Φ *ᵥ (X i.succ *ᵥ bb i.succ)) l| := by
        rw [Matrix.mulVec_sum, Finset.sum_apply]
        exact Finset.abs_sum_le_sum_abs _ _
      -- the first order plus the later ones
      have hsplit : (toRealMat Φ *ᵥ (X 0 *ᵥ bb 0) + toRealMat Φ *ᵥ ∑ i : Fin L'.length,
          X i.succ *ᵥ bb i.succ - ∑ j, bb 0 j • col j) l
          = (toRealMat Φ *ᵥ (X 0 *ᵥ bb 0) - ∑ j, bb 0 j • col j) l
            + (toRealMat Φ *ᵥ ∑ i : Fin L'.length, X i.succ *ᵥ bb i.succ) l := by
        simp only [Pi.add_apply, Pi.sub_apply]; ring
      rw [hsplit]
      have := abs_add_le ((toRealMat Φ *ᵥ (X 0 *ᵥ bb 0) - ∑ j, bb 0 j • col j) l)
        ((toRealMat Φ *ᵥ ∑ i : Fin L'.length, X i.succ *ᵥ bb i.succ) l)
      have := add_le_addUp (sumUp fun j => subUp (P0.sup l j) (P0.inf l j))
        ((L'.map fun X => (Interval.matMul (Interval.point Φ) X).materialiseMat).foldl
          (fun acc (X : Interval (Mat 𝕋 n p)) => addUp acc (sumUp fun j => X.magnitudeMat l j))
          FloatOps.zero)
      linarith

/-- The varying input over the step: the invariant's third part at `t + Δt`. -/
private theorem LinearSys.aux_inputStep (sys : LinearSys 𝕋 n) {s : Vec 𝕋 n}
    (hs : ∀ i, 0 < toReal (s i)) {Δt : 𝕋} (hΔt : 0 < toReal Δt)
    {I : LinearSys.VerifyInputSolution 𝕋 n p} {Mr : Mat ℝ n p}
    (hfacts : ∃ X : Fin I.V.length → Mat ℝ n p, (∀ i, X i ∈ (I.V[i.1]).toSet) ∧
      ∀ z ∈ sys.inputReach (S := ExactSet) ((fun β => Mr *ᵥ β) '' Set.Icc (-1) 1) (toReal Δt),
        ∃ b : Fin I.V.length → Fin p → ℝ, (∀ i c, |b i c| ≤ 1) ∧ ∃ y : Vec ℝ n,
          (∀ l, |y l| ≤ toReal (I.ρ l)) ∧ z = (∑ i, X i *ᵥ b i) + y) (budget : 𝕋)
    (st : LinearSys.VerifyZonoState 𝕋 n m) {t : ℝ} (ht : 0 ≤ t) (hφ : 0 ≤ toReal st.φ)
    (hρ : 0 ≤ toReal st.ρ)
    (hΦ : ∀ a : ℝ, 0 ≤ a → ∀ x : Vec ℝ n, (∀ k, |x k| ≤ a * toReal (s k)) → ∀ i,
      |((exp (t • toRealMat sys.A) - toRealMat st.Φ) *ᵥ x) i| ≤ toReal st.φ * a * toReal (s i))
    (hP : ∀ y ∈ sys.inputReach (S := ExactSet) ((fun β => Mr *ᵥ β) '' Set.Icc (-1) 1) t,
      ∃ y' ∈ LinearSys.verifyZonoGenSet (st.P.map toRealVec), ∃ e₁ e₂ : Vec ℝ n,
        (∀ i, |e₁ i| ≤ toReal (st.b i)) ∧ (∀ i, |e₂ i| ≤ toReal st.ρ * toReal (s i)) ∧
        y = y' + e₁ + e₂) : -- --- CONCL ---
    let inp := LinearSys.step_verifyZonoInputStepFloat s I budget st
    0 ≤ toReal inp.2.2 ∧
    ∀ y ∈ sys.inputReach (S := ExactSet) ((fun β => Mr *ᵥ β) '' Set.Icc (-1) 1) (t + toReal Δt),
      ∃ y' ∈ LinearSys.verifyZonoGenSet (inp.1.map toRealVec), ∃ e₁ e₂ : Vec ℝ n,
        (∀ i, |e₁ i| ≤ toReal (inp.2.1 i)) ∧ (∀ i, |e₂ i| ≤ toReal inp.2.2 * toReal (s i)) ∧
        y = y' + e₁ + e₂ := by -- --- PROOF ---
  intro inp
  set V : Set (Vec ℝ n) := (fun β => Mr *ᵥ β) '' Set.Icc (-1) 1 with hV
  set βU := LinearSys.step_verifyScaledVecFloat s fun l => addUp (I.V.foldl (fun acc X =>
    addUp acc (sumUp fun j => X.magnitudeMat l j)) zero) (I.ρ l) with hβU
  have hβU0 := LinearSys.aux_scaledVec_nonneg s (fun l => addUp (I.V.foldl (fun acc X =>
    addUp acc (sumUp fun j => X.magnitudeMat l j)) zero) (I.ρ l))
  have hinp22 : inp.2.2 = addUp st.ρ (mulUp st.φ βU) := rfl
  refine ⟨?_, fun y hy => ?_⟩
  · rw [hinp22]
    have := add_le_addUp st.ρ (mulUp st.φ βU)
    have := mul_le_mulUp st.φ βU
    nlinarith [mul_nonneg hφ hβU0]
  -- `P^V(t + Δt) = e^{tA} P^V(Δt) + P^V(t)`
  have hbdd : Bornology.IsBounded V :=
    (isCompact_Icc.image (Matrix.mulVecLin Mr).continuous_of_finiteDimensional).isBounded
  rw [add_comm t, sys.inputReach_separation_eq hΔt.le ht hbdd] at hy
  obtain ⟨_, ⟨z, hz, rfl⟩, yo, hyo, rfl⟩ := hy
  obtain ⟨X, hX, hzs⟩ := hfacts
  obtain ⟨bb, hbb, yr, hyr, rfl⟩ := hzs z hz
  obtain ⟨gn, hgn, hgnb⟩ := LinearSys.aux_orders st.Φ I.V X hX bb hbb
  obtain ⟨yo', hyo', e1o, e2o, he1o, he2o, rfl⟩ := hP yo hyo
  -- the box part: the old box, the first order's widths, the later orders, `Φ y`
  set e : Vec ℝ n := e1o + (toRealMat st.Φ *ᵥ ∑ i, X i *ᵥ bb i - gn) + toRealMat st.Φ *ᵥ yr
    with he
  set ord := LinearSys.step_verifyZonoOrdersFloat st.Φ I.V
  have hebox : ∀ l, |e l| ≤ toReal ((Interval.point fun l => addUp (addUp (st.b l) (ord.2 l))
      (sumUp fun j => mulUp (absolute (st.Φ l j)) (I.ρ j))).materialise.sup l) := by
    intro l
    rw [Interval.materialise_eq]
    have hpt : ∀ f : Vec 𝕋 n, (Interval.point f).sup l = f l := fun _ => rfl
    rw [hpt]
    have h1 := hgnb l
    -- the remainder carried by `Φ`
    have h2 : |(toRealMat st.Φ *ᵥ yr) l|
        ≤ toReal (sumUp fun j => mulUp (absolute (st.Φ l j)) (I.ρ j)) := by
      rw [show (toRealMat st.Φ *ᵥ yr) l = ∑ j, toRealMat st.Φ l j * yr j from rfl]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans (Finset.sum_le_sum fun j _ => ?_)
        (sum_le_sumUp _))
      have := mul_le_mulUp (absolute (st.Φ l j)) (I.ρ j)
      rw [toReal_absolute] at this
      rw [abs_mul]
      exact le_trans (mul_le_mul_of_nonneg_left (hyr j) (abs_nonneg _)) this
    have a1 := add_le_addUp (st.b l) (ord.2 l)
    have a2 := add_le_addUp (addUp (st.b l) (ord.2 l))
      (sumUp fun j => mulUp (absolute (st.Φ l j)) (I.ρ j))
    have t1 := abs_add_le ((e1o + (toRealMat st.Φ *ᵥ ∑ i, X i *ᵥ bb i - gn)) l)
      ((toRealMat st.Φ *ᵥ yr) l)
    have t2 := abs_add_le (e1o l) ((toRealMat st.Φ *ᵥ ∑ i, X i *ᵥ bb i - gn) l)
    rw [he]
    simp only [Pi.add_apply] at t1 t2 ⊢
    linarith [he1o l]
  obtain ⟨y', hy', e', he', heq⟩ := LinearSys.mem_verifyGirardReduceFloat st.P _ _ budget hyo'
    hgn hebox
  -- the error of `Φ`: `|z| ≤ βU s`
  have hz : ∀ k, |((∑ i, X i *ᵥ bb i) + yr) k| ≤ toReal βU * toReal (s k) := by
    refine LinearSys.aux_scaledVec hs _ fun l => ?_
    have hf := LinearSys.aux_le_foldl (fun X : Interval (Mat 𝕋 n p) =>
      sumUp fun j => X.magnitudeMat l j) I.V zero
    rw [toReal_zero, zero_add] at hf
    have hsum : |(∑ i, X i *ᵥ bb i) l| ≤ (I.V.map fun X : Interval (Mat 𝕋 n p) =>
        toReal (sumUp fun j => X.magnitudeMat l j)).sum := by
      rw [← List.ofFn_getElem_eq_map, List.sum_ofFn, Finset.sum_apply]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
      rw [show (X i *ᵥ bb i) l = ∑ j, X i l j * bb i j from rfl]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans (Finset.sum_le_sum fun j _ => ?_)
        (sum_le_sumUp _))
      obtain ⟨g1, g2⟩ := (Interval.mem_mat_iff.mp (hX i)) l j
      rw [abs_mul]
      refine le_trans (mul_le_mul_of_nonneg_left (hbb i j) (abs_nonneg _)) ?_
      rw [mul_one, Interval.magnitudeMat, toReal_maximum, toReal_absolute, toReal_absolute]
      exact abs_le_max_abs_abs g1 g2
    -- the orders' magnitudes plus the remainder
    have a1 := add_le_addUp (I.V.foldl (fun acc (X : Interval (Mat 𝕋 n p)) => addUp acc
      (sumUp fun j => X.magnitudeMat l j)) FloatOps.zero) (I.ρ l)
    have := abs_add_le ((∑ i, X i *ᵥ bb i) l) (yr l)
    simp only [Pi.add_apply]
    linarith [hyr l]
  have hzΦ := hΦ (toReal βU) hβU0 _ hz
  -- the reduced generators and box, the scaled error `ρ + φ βU`
  refine ⟨y', hy', e', e2o + (exp (t • toRealMat sys.A) - toRealMat st.Φ) *ᵥ
    ((∑ i, X i *ᵥ bb i) + yr), he', fun i => ?_, ?_⟩
  · rw [hinp22]
    have a := add_le_addUp st.ρ (mulUp st.φ βU)
    have b := mul_le_mulUp st.φ βU
    have hsi := (hs i).le
    have key : (toReal st.ρ + toReal st.φ * toReal βU) * toReal (s i)
        ≤ toReal (addUp st.ρ (mulUp st.φ βU)) * toReal (s i) :=
      mul_le_mul_of_nonneg_right (by linarith) hsi
    rw [add_mul] at key
    have := abs_add_le (e2o i) (((exp (t • toRealMat sys.A) - toRealMat st.Φ) *ᵥ
      ((∑ i, X i *ᵥ bb i) + yr)) i)
    simp only [Pi.add_apply] at *
    linarith [he2o i, hzΦ i]
  · -- `e^{tA} z + yo = Φ z + (e^{tA} − Φ) z + yo`
    have hsplit : exp (t • toRealMat sys.A) *ᵥ ((∑ i, X i *ᵥ bb i) + yr)
        = toRealMat st.Φ *ᵥ ((∑ i, X i *ᵥ bb i) + yr)
          + (exp (t • toRealMat sys.A) - toRealMat st.Φ) *ᵥ ((∑ i, X i *ᵥ bb i) + yr) := by
      rw [Matrix.sub_mulVec]; abel
    have heq' : yo' + gn + e = y' + e' := heq
    rw [he] at heq'
    change exp (t • toRealMat sys.A) *ᵥ ((∑ i, X i *ᵥ bb i) + yr) + (yo' + e1o + e2o) = _
    rw [hsplit, Matrix.mulVec_add]
    calc toRealMat st.Φ *ᵥ (∑ i, X i *ᵥ bb i) + toRealMat st.Φ *ᵥ yr
          + (exp (t • toRealMat sys.A) - toRealMat st.Φ) *ᵥ ((∑ i, X i *ᵥ bb i) + yr)
          + (yo' + e1o + e2o)
        = (yo' + gn + (e1o + (toRealMat st.Φ *ᵥ ∑ i, X i *ᵥ bb i - gn)
          + toRealMat st.Φ *ᵥ yr)) + (e2o + (exp (t • toRealMat sys.A) - toRealMat st.Φ) *ᵥ
            ((∑ i, X i *ᵥ bb i) + yr)) := by abel
      _ = y' + e' + (e2o + (exp (t • toRealMat sys.A) - toRealMat st.Φ) *ᵥ
            ((∑ i, X i *ᵥ bb i) + yr)) := by rw [heq']

omit [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] in
/-- Two lists of functions related entry by entry. -/
private theorem LinearSys.aux_forall₂_ofFn {α β : Type} {R : α → β → Prop} : -- --- CONCL ---
    ∀ {k : ℕ} (f : Fin k → α) (g : Fin k → β), (∀ j, R (f j) (g j)) →
      List.Forall₂ R (List.ofFn f) (List.ofFn g) := by -- --- PROOF ---
  intro k
  induction k with
  | zero => intro f g _; simp
  | succ k ih =>
    intro f g h
    rw [List.ofFn_succ, List.ofFn_succ]
    exact List.Forall₂.cons (h 0) (ih _ _ fun j => h j.succ)

/-- What the parts `K` hold of a curvature `κ` at the coefficients `b`: a value of the center's
boxes, one of the generators' box times `b`, and a rest within the radius. -/
private def LinearSys.aux_IsCurvature (K : LinearSys.VerifyZonoCurvature 𝕋 n m) (b : Fin m → ℝ)
    (κ : Vec ℝ n) : Prop :=
  ∃ (kc g : Vec ℝ n) (N : Mat ℝ n m) (kr : Vec ℝ n), κ = kc + g + N *ᵥ b + kr ∧
    (∀ l, toReal (K.wc.inf l 0) ≤ kc l ∧ kc l ≤ toReal (K.wc.sup l 0)) ∧
    (∀ l, toReal (K.gu.inf l 0) ≤ g l ∧ g l ≤ toReal (K.gu.sup l 0)) ∧
    N ∈ K.WG.toSet ∧ ∀ l, |kr l| ≤ toReal (K.wr l)

/-- A matrix of an interval matrix is within its radius of its center. -/
private theorem LinearSys.aux_matMid {F : Interval (Mat 𝕋 n n)} {N : Mat ℝ n n}
    (hN : N ∈ F.toSet) (j l : Fin n) : -- --- CONCL ---
    |N j l - toReal ((LinearSys.step_verifyMatMidFloat F).1 j l)|
      ≤ toReal ((LinearSys.step_verifyMatMidFloat F).2 j l) := by -- --- PROOF ---
  obtain ⟨f1, f2⟩ := Interval.mem_mat_iff.mp hN j l
  simp only [LinearSys.step_verifyMatMidFloat, Interval.materialiseMat_eq, Interval.point]
  set mid := addUp (F.inf j l) (halfUp (subUp (F.sup j l) (F.inf j l)))
  have a := sub_le_subUp (F.sup j l) mid
  have b := sub_le_subUp mid (F.inf j l)
  rw [toReal_maximum, abs_le]
  constructor
  · linarith [le_max_right (toReal (subUp (F.sup j l) mid)) (toReal (subUp mid (F.inf j l)))]
  · linarith [le_max_left (toReal (subUp (F.sup j l) mid)) (toReal (subUp mid (F.inf j l)))]

/-- `|N x| ≤ Y y` for `|N| ≤ Y`, `|x| ≤ y`, the product's row a rounded sum. -/
private theorem LinearSys.aux_abs_mulVec {N : Mat ℝ n n} {Y : Vec 𝕋 n} {x : Vec ℝ n} {y : Vec 𝕋 n}
    {l : Fin n} (hN : ∀ k, |N l k| ≤ toReal (Y k))
    (hx : ∀ k, |x k| ≤ toReal (y k)) : -- --- CONCL ---
    |(N *ᵥ x) l| ≤ toReal (sumUp fun k => mulUp (Y k) (y k)) := by -- --- PROOF ---
  rw [show (N *ᵥ x) l = ∑ k, N l k * x k from rfl]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans (Finset.sum_le_sum fun k _ => ?_)
    (sum_le_sumUp _))
  rw [abs_mul]
  exact le_trans (mul_le_mul (hN k) (hx k) (abs_nonneg _) (le_trans (abs_nonneg _) (hN k)))
    (mul_le_mulUp _ _)

/-- `Σⱼ N_lj bⱼ` within the row sums of the magnitudes that bound `N`. -/
private theorem LinearSys.aux_abs_mulVec_unit {N : Mat ℝ n m} {Y : Fin m → 𝕋} {b : Fin m → ℝ}
    {l : Fin n} (hN : ∀ j, |N l j| ≤ toReal (Y j)) (hb : ∀ j, |b j| ≤ 1) : -- --- CONCL ---
    |(N *ᵥ b) l| ≤ toReal (sumUp Y) := by -- --- PROOF ---
  rw [show (N *ᵥ b) l = ∑ j, N l j * b j from rfl]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans (Finset.sum_le_sum fun j _ => ?_)
    (sum_le_sumUp _))
  rw [abs_mul]
  exact le_trans (mul_le_mul_of_nonneg_left (hb j) (abs_nonneg _)) (by rw [mul_one]; exact hN j)

/-- The curvature from the state's matrices: `F_τ z = F_c c + (F_c G) b + (F_τ - F_c) z`. -/
private theorem LinearSys.aux_curvature {F : Interval (Mat 𝕋 n n)} {gu : Interval (Mat 𝕋 n 1)}
    (st : LinearSys.VerifyZonoState 𝕋 n m) {b : Fin m → ℝ} (hb : ∀ j, |b j| ≤ 1)
    {Fτ : Mat ℝ n n} (hFτ : Fτ ∈ F.toSet) {gτ : Vec ℝ n}
    (hgτ : ∀ l, toReal (gu.inf l 0) ≤ gτ l ∧ gτ l ≤ toReal (gu.sup l 0)) : -- --- CONCL ---
    LinearSys.aux_IsCurvature (LinearSys.step_verifyCurvatureFloat F gu st) b
      (Fτ *ᵥ (toRealVec st.c + toRealMat st.G *ᵥ b) + gτ) := by -- --- PROOF ---
  set M := LinearSys.step_verifyMatMidFloat F with hM
  set z := toRealVec st.c + toRealMat st.G *ᵥ b with hz
  refine ⟨toRealMat M.1 *ᵥ toRealVec st.c, gτ, toRealMat M.1 * toRealMat st.G,
    (Fτ - toRealMat M.1) *ᵥ z, ?_, fun l => LinearSys.aux_mulVec_mem M.1 st.c l, hgτ, ?_,
    fun l => ?_⟩
  · -- `F_τ z` about the center `F_c`
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_add (toRealMat M.1)]
    abel
  · simp only [LinearSys.step_verifyCurvatureFloat, Interval.materialiseMat_eq]
    exact Interval.matMul_outer _ _ (Interval.mem_point M.1) (Interval.mem_point st.G)
  · simp only [LinearSys.step_verifyCurvatureFloat, Interval.materialise_eq]
    exact LinearSys.aux_abs_mulVec (fun k => LinearSys.aux_matMid hFτ l k)
      (LinearSys.aux_mag st hb)

/-- The curvature from the speed: `G_τ (A z + u)` with `A z + u = v + V b + δ`, `|δ| ≤ dev`. -/
private theorem LinearSys.aux_speedCurvature {S : LinearSys.VerifyZonoSpeed 𝕋 n}
    (st : LinearSys.VerifyZonoState 𝕋 n m) {b : Fin m → ℝ} (hb : ∀ j, |b j| ≤ 1)
    {Gτ : Mat ℝ n n} (hGτ : Gτ ∈ S.G.toSet) {u : Mat ℝ n 1} (hu : u ∈ S.u₀.toSet) : -- --- CONCL ---
    LinearSys.aux_IsCurvature (LinearSys.step_verifySpeedCurvatureFloat S st) b
      (Gτ *ᵥ (toRealMat S.A *ᵥ (toRealVec st.c + toRealMat st.G *ᵥ b) + fun l => u l 0))
    := by -- --- PROOF ---
  unfold LinearSys.step_verifySpeedCurvatureFloat
  dsimp only
  set Ac := Interval.matMul (Interval.point S.A) (Interval.point fun l (_ : Fin 1) => st.c l)
  set v := LinearSys.step_verifyMidFloat ⟨fun l => addDown (Ac.inf l 0) (S.u₀.inf l 0),
    fun l => addUp (Ac.sup l 0) (S.u₀.sup l 0)⟩ with hv
  set V := (Interval.matMul (Interval.point S.A) (Interval.point st.G)).materialiseMat with hV
  set M := LinearSys.step_verifyMatMidFloat S.G
  set st' : LinearSys.VerifyZonoState 𝕋 n m := { st with c := v.1, G := V.sup } with hst'
  -- the speed about its float zonotope
  set δ : Vec ℝ n := (toRealMat S.A *ᵥ toRealVec st.c + (fun l => u l 0) - toRealVec v.1)
    + (toRealMat S.A * toRealMat st.G - toRealMat V.sup) *ᵥ b with hδ
  have hsplit : toRealMat S.A *ᵥ (toRealVec st.c + toRealMat st.G *ᵥ b) + (fun l => u l 0)
      = (toRealVec st'.c + toRealMat st'.G *ᵥ b) + δ := by
    rw [hδ, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_add]
    simp only [hst']
    abel
  -- `|δ|` within the center's half-width and the widths of `A G`
  have hδb : ∀ l, |δ l| ≤ toReal ((Interval.point fun l => addUp (v.2 l)
      (sumUp fun j => subUp (V.sup l j) (V.inf l j))).materialise.sup l) := by
    intro l
    have h1 : |(toRealMat S.A *ᵥ toRealVec st.c + fun l => u l 0) l - toReal (v.1 l)|
        ≤ toReal (v.2 l) := by
      refine LinearSys.aux_mid (Interval.mem_vec_iff.mpr fun i => ?_) l
      obtain ⟨w1, w2⟩ := LinearSys.aux_mulVec_mem S.A st.c i
      obtain ⟨g1, g2⟩ := Interval.mem_mat_iff.mp hu i 0
      have a1 := addDown_le_add (Ac.inf i 0) (S.u₀.inf i 0)
      have a2 := add_le_addUp (Ac.sup i 0) (S.u₀.sup i 0)
      simp only [Pi.add_apply]
      constructor <;> linarith
    -- the generators
    have h2 : |((toRealMat S.A * toRealMat st.G - toRealMat V.sup) *ᵥ b) l|
        ≤ toReal (sumUp fun j => subUp (V.sup l j) (V.inf l j)) := by
      refine LinearSys.aux_abs_mulVec_unit (fun j => ?_) hb
      have hm : toRealMat S.A * toRealMat st.G ∈ V.toSet := by
        rw [hV, Interval.materialiseMat_eq]
        exact Interval.matMul_outer _ _ (Interval.mem_point S.A) (Interval.mem_point st.G)
      obtain ⟨g1, g2⟩ := Interval.mem_mat_iff.mp hm l j
      have a := sub_le_subUp (V.sup l j) (V.inf l j)
      rw [Matrix.sub_apply, abs_le]
      simp only [toRealMat] at g1 g2 ⊢
      constructor <;> linarith
    rw [Interval.materialise_eq]
    refine le_trans ?_ (add_le_addUp _ _)
    exact le_trans (abs_add_le _ _) (add_le_add h1 h2)
  -- `G_τ` of the float speed by its matrices, `G_τ δ` in the radius
  obtain ⟨kc, g, N, kr, he, hkc, hg, hN, hkr⟩ := LinearSys.aux_curvature
    (gu := Interval.point fun _ _ => (zero : 𝕋)) st' hb hGτ (gτ := 0)
    (fun l => by simp [Interval.point, toReal_zero])
  refine ⟨kc, g, N, kr + Gτ *ᵥ δ, ?_, hkc, hg, hN, fun l => ?_⟩
  · rw [hsplit, Matrix.mulVec_add, ← add_assoc, ← he, add_zero]
  · simp only [Interval.materialise_eq]
    refine le_trans (abs_add_le _ _) (le_trans (add_le_add (hkr l) ?_) (add_le_addUp _ _))
    refine LinearSys.aux_abs_mulVec (fun k => ?_)
      (by simpa only [Interval.materialise_eq] using hδb)
    -- `|G_τ| ≤ |G_c| + G_r`
    have h1 := LinearSys.aux_matMid hGτ l k
    have h2 := abs_sub_abs_le_abs_sub (Gτ l k) (toReal (M.1 l k))
    have h3 := add_le_addUp (absolute (M.1 l k)) (M.2 l k)
    rw [toReal_absolute] at h3
    linarith

/-- `(∫₀^t e^{σA} dσ) A = A ∫₀^t e^{σA} dσ = e^{tA} - 1`. -/
private theorem LinearSys.aux_expIntegral_mul (A : Mat ℝ n n) (t : ℝ) : -- --- CONCL ---
    Real.MatExp.expIntegral A t * A = exp (t • A) - 1 := by -- --- PROOF ---
  rw [← CORALean.Real.MatExp.mul_expIntegral, Real.MatExp.expIntegral]
  rw [← (Real.MatExp.summable_expIntegral A t).tsum_mul_right,
    ← (Real.MatExp.summable_expIntegral A t).tsum_mul_left]
  refine tsum_congr fun i => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, ← pow_succ, ← pow_succ']

set_option maxHeartbeats 1000000 in -- the time-interval set is unfolded with its `let`s
/-- The time-interval set holds every state over the step plus every input contribution. -/
private theorem LinearSys.aux_interval {s : Vec 𝕋 n} (hs : ∀ i, 0 < toReal (s i))
    {F : Interval (Mat 𝕋 n n)} {K : LinearSys.VerifyZonoCurvature 𝕋 n m}
    (st st' : LinearSys.VerifyZonoState 𝕋 n m)
    (hh : 0 ≤ toReal st.h) (hh' : 0 ≤ toReal st'.h) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {b : Fin m → ℝ} (hb : ∀ j, |b j| ≤ 1) {ε R : Vec ℝ n}
    (hε : ∀ k, |ε k| ≤ toReal st.h * toReal (s k))
    (hR : ∀ k, |R k| ≤ toReal st'.h * toReal (s k)) {Fτ : Mat ℝ n n} (hFτ : Fτ ∈ F.toSet)
    {κ : Vec ℝ n} (hκ : LinearSys.aux_IsCurvature K b κ)
    {y₂ e₁ e₂ : Vec ℝ n} (hy₂ : y₂ ∈ LinearSys.verifyZonoGenSet (st'.P.map toRealVec))
    (he₁ : ∀ i, |e₁ i| ≤ toReal (st'.b i))
    (he₂ : ∀ i, |e₂ i| ≤ toReal st'.ρ * toReal (s i)) : -- --- CONCL ---
    let z := toRealVec st.c + toRealMat st.G *ᵥ b
    let z' := toRealVec st'.c + toRealMat st'.G *ᵥ b
    (1 - lam) • z + lam • (z' + R) + κ
        + ((1 - lam) • (1 : Mat ℝ n n) + Fτ) *ᵥ ε + (y₂ + e₁ + e₂)
      ∈ (LinearSys.step_verifyZonoIntervalFloat s F K st st').toSetAt
        (List.ofFn b) := by -- --- PROOF ---
  intro z z'
  have hsr : ∀ i, 0 < toRealVec s i := hs
  unfold LinearSys.step_verifyZonoIntervalFloat
  dsimp only
  obtain ⟨kc, gτ, N, kr, rfl, hkc, hgτ, hN, hkr⟩ := hκ
  set Fc := (LinearSys.step_verifyMatMidFloat F).1
  set Fr := (LinearSys.step_verifyMatMidFloat F).2
  set nF := LinearSys.step_verifyScaledNormFloat s fun j l => addUp (absolute (Fc j l)) (Fr j l)
  set γ := addUp FloatOps.one nF with hγ
  set e := addUp (addUp st'.h (mulUp γ st.h)) st'.ρ with he
  -- the entries of `F_τ` about `F`'s center
  have hFcr : ∀ j l, |Fτ j l - toReal (Fc j l)| ≤ toReal (Fr j l) := LinearSys.aux_matMid hFτ
  -- `e^{τA} ε` within `γ h s`
  have hFn : ‖Real.MatExp.scaleConj (toRealVec s) Fτ‖ ≤ toReal nF := by
    refine LinearSys.aux_norm hs _ fun j k => ?_
    have := add_le_addUp (absolute (Fc j k)) (Fr j k)
    rw [toReal_absolute] at this
    have h1 := hFcr j k
    have := abs_sub_abs_le_abs_sub (Fτ j k) (toReal (Fc j k))
    exact le_trans (show |Fτ j k| ≤ toReal (addUp (absolute (Fc j k)) (Fr j k)) by linarith)
      (le_abs_self _)
  -- `((1 − λ) I + F_τ) ε` within `γ h s`
  have hεb : ∀ i, |(((1 - lam) • (1 : Mat ℝ n n) + Fτ) *ᵥ ε) i|
      ≤ toReal γ * toReal st.h * toReal (s i) := by
    intro i
    have h2 := LinearSys.aux_scaled hsr hFn hh hε i
    have hsplit : (((1 - lam) • (1 : Mat ℝ n n) + Fτ) *ᵥ ε) i = (1 - lam) * ε i + (Fτ *ᵥ ε) i := by
      simp [Matrix.add_mulVec, Matrix.smul_mulVec]
    rw [hsplit]
    have hsi := hs i
    have k1 : |(1 - lam) * ε i| ≤ (1 - lam) * (toReal st.h * toReal (s i)) := by
      rw [abs_mul, abs_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left (hε i) (by linarith)
    -- `1 + ‖F_τ‖ ≤ γ`
    have hγ' : toReal FloatOps.one + toReal nF ≤ toReal γ := add_le_addUp _ _
    rw [toReal_one] at hγ'
    have hhs := mul_nonneg hh hsi.le
    have key : (1 + toReal nF) * (toReal st.h * toReal (s i))
        ≤ toReal γ * (toReal st.h * toReal (s i)) :=
      mul_le_mul_of_nonneg_right hγ' hhs
    have := abs_add_le ((1 - lam) * ε i) ((Fτ *ᵥ ε) i)
    have e1 : toRealVec s i = toReal (s i) := rfl
    rw [e1] at h2
    nlinarith
  -- the center, the generators of `linComb`, the box
  set cr := toRealVec st.c
  set cr' := toRealVec st'.c
  set Gr := toRealMat st.G
  set Gr' := toRealMat st'.G
  set ĉ : Vec ℝ n := (1 / 2 : ℝ) • (cr + cr') + kc + gτ with hĉ
  -- the center `(c + c')/2` plus the curvature's in its box
  have hĉm : ĉ ∈ (⟨fun l => addDown (addDown (halfDown (addDown (st.c l) (st'.c l))) (K.wc.inf l 0))
      (K.gu.inf l 0), fun l => addUp (addUp (halfUp (addUp (st.c l) (st'.c l))) (K.wc.sup l 0))
      (K.gu.sup l 0)⟩ : Interval (Vec 𝕋 n)).toSet := by
    rw [Interval.mem_vec_iff]
    intro l
    obtain ⟨w1, w2⟩ := hkc l
    obtain ⟨g1, g2⟩ := hgτ l
    have a1 := addDown_le_add (st.c l) (st'.c l)
    have a2 := add_le_addUp (st.c l) (st'.c l)
    have a3 := addDown_le_add (halfDown (addDown (st.c l) (st'.c l))) (K.wc.inf l 0)
    have a4 := add_le_addUp (halfUp (addUp (st.c l) (st'.c l))) (K.wc.sup l 0)
    have a5 := addDown_le_add (addDown (halfDown (addDown (st.c l) (st'.c l))) (K.wc.inf l 0))
      (K.gu.inf l 0)
    have a6 := add_le_addUp (addUp (halfUp (addUp (st.c l) (st'.c l))) (K.wc.sup l 0))
      (K.gu.sup l 0)
    have h1 := halfDown_le (addDown (st.c l) (st'.c l))
    have h2 := le_halfUp (addUp (st.c l) (st'.c l))
    simp only [hĉ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cr, cr', toRealVec]
    constructor <;> linarith
  -- the generators of `linComb`, each in its box
  set g₁ : Fin m → Vec ℝ n := fun j l => (Gr l j + Gr' l j) / 2 with hg₁
  set g₂ : Fin m → Vec ℝ n := fun j l => (Gr l j - Gr' l j) / 2 with hg₂
  set g₃ : Vec ℝ n := fun l => (cr l - cr' l) / 2 with hg₃
  have hL : List.Forall₂ (fun (g : Vec ℝ n) (I : Interval (Vec 𝕋 n)) => g ∈ I.toSet)
      (List.ofFn g₁ ++ List.ofFn g₂ ++ [g₃])
      ((List.ofFn fun j : Fin m => (⟨fun l => halfDown (addDown (st.G l j) (st'.G l j)),
        fun l => halfUp (addUp (st.G l j) (st'.G l j))⟩ : Interval (Vec 𝕋 n))) ++
      (List.ofFn fun j : Fin m => (⟨fun l => halfDown (subDown (st.G l j) (st'.G l j)),
        fun l => halfUp (subUp (st.G l j) (st'.G l j))⟩ : Interval (Vec 𝕋 n))) ++
      [(⟨fun l => halfDown (subDown (st.c l) (st'.c l)),
        fun l => halfUp (subUp (st.c l) (st'.c l))⟩ : Interval (Vec 𝕋 n))]) := by
    -- `(G + G')/2`, `(G − G')/2`, `(c − c')/2`, each between its halves rounded
    refine List.rel_append (List.rel_append (LinearSys.aux_forall₂_ofFn _ _ fun j => ?_)
      (LinearSys.aux_forall₂_ofFn _ _ fun j => ?_)) (List.Forall₂.cons ?_ List.Forall₂.nil)
    · rw [Interval.mem_vec_iff]; intro l
      have a1 := addDown_le_add (st.G l j) (st'.G l j)
      have a2 := add_le_addUp (st.G l j) (st'.G l j)
      have h1 := halfDown_le (addDown (st.G l j) (st'.G l j))
      have h2 := le_halfUp (addUp (st.G l j) (st'.G l j))
      simp only [hg₁, Gr, Gr', toRealMat]
      constructor <;> linarith
    · rw [Interval.mem_vec_iff]; intro l
      have a1 := subDown_le_sub (st.G l j) (st'.G l j)
      have a2 := sub_le_subUp (st.G l j) (st'.G l j)
      have h1 := halfDown_le (subDown (st.G l j) (st'.G l j))
      have h2 := le_halfUp (subUp (st.G l j) (st'.G l j))
      simp only [hg₂, Gr, Gr', toRealMat]
      constructor <;> linarith
    -- the generator of the centers
    · rw [Interval.mem_vec_iff]; intro l
      have a1 := subDown_le_sub (st.c l) (st'.c l)
      have a2 := sub_le_subUp (st.c l) (st'.c l)
      have h1 := halfDown_le (subDown (st.c l) (st'.c l))
      have h2 := le_halfUp (subUp (st.c l) (st'.c l))
      simp only [hg₃, cr, cr', toRealVec]
      constructor <;> linarith
  -- CORA's `linComb` as a combination, `β = 1 − 2λ`
  set β := 1 - 2 * lam with hβ
  have hβ1 : |β| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  set y₁ := (∑ j, b j • g₁ j + ∑ j, (β * b j) • g₂ j) + β • g₃ with hy₁
  have hy₁m : y₁ ∈ LinearSys.verifyZonoGenAt (List.ofFn b)
      (List.ofFn g₁ ++ List.ofFn g₂ ++ [g₃]) := by
    refine LinearSys.aux_genAt_append (L₂ := [g₃]) (y := β • g₃)
      ⟨β, hβ1, 0, rfl, by simp⟩ _ _ _
      (LinearSys.aux_genAt_append
        (LinearSys.aux_sum_smul_mem_genSet _ fun j => ?_) _ _ _
        (LinearSys.aux_sum_smul_mem_genAt _ b))
    rw [abs_mul]; exact le_trans (mul_le_mul hβ1 (hb j) (abs_nonneg _) zero_le_one) (by simp)
  -- the box: the input's, the curvature's generators and rest, and the scaled errors
  set eb : Vec ℝ n := e₁ + N *ᵥ b + kr
    + (lam • R + ((1 - lam) • (1 : Mat ℝ n n) + Fτ) *ᵥ ε + e₂) with heb
  have hebm : ∀ l, |eb l| ≤ toReal (addUp (addUp (addUp (st'.b l)
      (sumUp fun j => K.WG.magnitudeMat l j)) (K.wr l))
      (mulUp (s l) e)) := by
    intro l
    have k1 : |(N *ᵥ b) l| ≤ toReal (sumUp fun j => K.WG.magnitudeMat l j) := by
      refine LinearSys.aux_abs_mulVec_unit (fun j => ?_) hb
      obtain ⟨g1, g2⟩ := (Interval.mem_mat_iff.mp hN) l j
      rw [Interval.magnitudeMat, toReal_maximum, toReal_absolute, toReal_absolute]
      exact abs_le_max_abs_abs g1 g2
    -- the scaled errors
    have hsl := hs l
    have k3 : |(lam • R + ((1 - lam) • (1 : Mat ℝ n n) + Fτ) *ᵥ ε + e₂) l|
        ≤ toReal (mulUp (s l) e) := by
      have hR' : |lam * R l| ≤ toReal st'.h * toReal (s l) := by
        rw [abs_mul, abs_of_nonneg hlam0]
        have := hR l
        have hhs := mul_nonneg hh' hsl.le
        nlinarith [abs_nonneg (R l)]
      -- `h' + γ h + ρ'` rounded up
      have a1 := add_le_addUp st'.h (mulUp γ st.h)
      have a2 := add_le_addUp (addUp st'.h (mulUp γ st.h)) st'.ρ
      have a3 := mul_le_mulUp γ st.h
      have a4 := mul_le_mulUp (s l) e
      have hesum : toReal st'.h + toReal γ * toReal st.h + toReal st'.ρ ≤ toReal e := by
        rw [he]; linarith
      have key := mul_le_mul_of_nonneg_left hesum hsl.le
      have := abs_add_le (lam * R l + (((1 - lam) • (1 : Mat ℝ n n) + Fτ) *ᵥ ε) l)
        (e₂ l)
      have := abs_add_le (lam * R l) ((((1 - lam) • (1 : Mat ℝ n n) + Fτ) *ᵥ ε) l)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hεl := hεb l
      have he₂l := he₂ l
      nlinarith
    -- the four parts against the box rounded up
    have a1 := add_le_addUp (st'.b l) (sumUp fun j => K.WG.magnitudeMat l j)
    have a2 := add_le_addUp (addUp (st'.b l) (sumUp fun j => K.WG.magnitudeMat l j))
      (K.wr l)
    have a3 := add_le_addUp (addUp (addUp (st'.b l) (sumUp fun j => K.WG.magnitudeMat l j))
      (K.wr l)) (mulUp (s l) e)
    have t1 := abs_add_le ((e₁ + N *ᵥ b + kr) l)
      ((lam • R + ((1 - lam) • (1 : Mat ℝ n n) + Fτ) *ᵥ ε + e₂) l)
    have t2 := abs_add_le ((e₁ + N *ᵥ b) l) (kr l)
    have t3 := abs_add_le (e₁ l) ((N *ᵥ b) l)
    rw [heb]
    simp only [Pi.add_apply] at t1 t2 t3 k3 ⊢
    linarith [he₁ l, hkr l]
  -- the point is the center plus the spans plus the box
  have S1 : ∑ j, b j • g₁ j = (1 / 2 : ℝ) • (Gr *ᵥ b + Gr' *ᵥ b) := by
    funext l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, hg₁]
    rw [show (Gr *ᵥ b) l = ∑ j, Gr l j * b j from rfl,
      show (Gr' *ᵥ b) l = ∑ j, Gr' l j * b j from rfl, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have S2 : ∑ j, (β * b j) • g₂ j = (β / 2) • (Gr *ᵥ b - Gr' *ᵥ b) := by
    funext l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, hg₂]
    rw [show (Gr *ᵥ b) l = ∑ j, Gr l j * b j from rfl,
      show (Gr' *ᵥ b) l = ∑ j, Gr' l j * b j from rfl, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have S3 : g₃ = (1 / 2 : ℝ) • (cr - cr') := by
    funext l; simp only [hg₃, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]; ring
  -- the parts of the curvature in the center, the spans and the box
  have heq : (1 - lam) • z + lam • (z' + R) + (kc + gτ + N *ᵥ b + kr)
      + ((1 - lam) • (1 : Mat ℝ n n) + Fτ) *ᵥ ε + (y₂ + e₁ + e₂)
      = ĉ + y₁ + y₂ + eb := by
    rw [hĉ, hy₁, heb, S1, S2, S3, hβ]
    simp only [z, z']
    module
  rw [heq]
  exact LinearSys.aux_ofBoxes hĉm hL (by simpa [List.mem_ofFn] using hb) hy₁m hy₂ hebm


/-- The zonotope at the end of the step holds every point of the state that encloses it. -/
private theorem LinearSys.aux_stop {s : Vec 𝕋 n} (hs : ∀ i, 0 < toReal (s i))
    (st : LinearSys.VerifyZonoState 𝕋 n m) {b : Fin m → ℝ}
    {x y₁ e₁ e₂ : Vec ℝ n}
    (hx : ∀ i, |(x - (toRealVec st.c + toRealMat st.G *ᵥ b)) i| ≤ toReal st.h * toReal (s i))
    (hy₁ : y₁ ∈ LinearSys.verifyZonoGenSet (st.P.map toRealVec))
    (he₁ : ∀ i, |e₁ i| ≤ toReal (st.b i))
    (he₂ : ∀ i, |e₂ i| ≤ toReal st.ρ * toReal (s i)) : -- --- CONCL ---
    x + (y₁ + e₁ + e₂)
      ∈ (LinearSys.step_verifyZonoStopFloat s st).toSetAt (List.ofFn b) := by -- --- PROOF ---
  -- the generators `G b` and `y₁`, then the box and the two errors
  have hG : toRealMat st.G *ᵥ b ∈ LinearSys.verifyZonoGenAt (List.ofFn b)
      ((List.ofFn fun j : Fin m => fun l => st.G l j).map toRealVec) := by
    rw [List.map_ofFn]
    have h := LinearSys.aux_sum_smul_mem_genAt (fun j : Fin m => fun l => toReal (st.G l j)) b
    have heq : toRealMat st.G *ᵥ b = ∑ j, b j • (fun l => toReal (st.G l j)) := by
      funext l
      simp only [Matrix.mulVec, dotProduct, toRealMat, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [heq]
    exact h
  refine ⟨toRealMat st.G *ᵥ b + y₁, ?_,
    (x - (toRealVec st.c + toRealMat st.G *ᵥ b)) + e₁ + e₂, fun i => ?_, ?_⟩
  · unfold LinearSys.step_verifyZonoStopFloat
    rw [List.map_append]
    exact LinearSys.aux_genAt_append hy₁ _ _ _ hG
  · unfold LinearSys.step_verifyZonoStopFloat
    simp only [Interval.materialise_eq, Interval.point, Pi.add_apply]
    -- `b + s (h + ρ)`, every operation rounded up
    have h1 := add_le_addUp (st.b i) (mulUp (s i) (addUp st.h st.ρ))
    have h2 := mul_le_mulUp (s i) (addUp st.h st.ρ)
    have h3 := mul_le_mul_of_nonneg_left (add_le_addUp st.h st.ρ) (hs i).le
    have h4 := abs_add_le ((x - (toRealVec st.c + toRealMat st.G *ᵥ b)) i + e₁ i) (e₂ i)
    have h5 := abs_add_le ((x - (toRealVec st.c + toRealMat st.G *ᵥ b)) i) (e₁ i)
    nlinarith [hx i, he₁ i, he₂ i]
  · unfold LinearSys.step_verifyZonoStopFloat
    dsimp only
    abel


-- =======================================  MAIN THEOREM  ======================================= --

set_option maxHeartbeats 1000000 in -- the step is unfolded match by match
theorem LinearSys.verifyZonoStepFloat_sound (sys : LinearSys 𝕋 n) {s : Vec 𝕋 n}
    (hs : ∀ i, 0 < toReal (s i)) {u0r : Mat ℝ n 1} {Mr : Mat ℝ n p} (C : Mat 𝕋 q n) {full : Bool}
    {Lv : LinearSys.VerifyZonoLevel 𝕋 n p}
    (hL : sys.IsVerifyZonoLevel (toRealVec s) u0r Mr full Lv) {c₀ : Vec ℝ n} {G₀ : Mat ℝ n m}
    {t : ℝ} {st : LinearSys.VerifyZonoState 𝕋 n m}
    (hinv : sys.IsVerifyZonoInvariant (toRealVec s) c₀ G₀ (fun l => u0r l 0)
      ((fun β => Mr *ᵥ β) '' Set.Icc (-1) 1) t st)
    (cert : Option (Mat 𝕋 n n × Mat 𝕋 n n × 𝕋 × 𝕋))
    (hwt : sys.IsVerifyZonoWeighted cert (toRealVec s) c₀ G₀ (fun l => u0r l 0) t st)
    (budget : 𝕋) : -- --- CONCL ---
    ∀ r ∈ LinearSys.verifyZonoStepFloat s C
      (cert.map fun (P, L, a, σ) => Krylov.lyapunovCertificateFloat sys.A P L a σ) full budget Lv
        st,
    sys.IsVerifyZonoInvariant (toRealVec s) c₀ G₀ (fun l => u0r l 0)
      ((fun β => Mr *ᵥ β) '' Set.Icc (-1) 1) (t + toReal Lv.Δt) r.state ∧
    sys.IsVerifyZonoWeighted cert (toRealVec s) c₀ G₀ (fun l => u0r l 0) (t + toReal Lv.Δt)
      r.state ∧ r.sets.isSome = full ∧
    ∀ Z Y Ye, r.sets = some (Z, Y, Ye) → ∀ b : Fin m → ℝ, (∀ j, |b j| ≤ 1) →
      ∀ τ : ℝ, 0 ≤ τ → τ ≤ toReal Lv.Δt →
      ∀ y ∈ sys.inputReach (S := ExactSet) ((fun β => Mr *ᵥ β) '' Set.Icc (-1) 1) (t + τ),
        let x := exp ((t + τ) • toRealMat sys.A) *ᵥ (c₀ + G₀ *ᵥ b)
          + Real.MatExp.expIntegral (toRealMat sys.A) (t + τ) *ᵥ (fun l => u0r l 0) + y
        toRealMat C *ᵥ x ∈ Y.toSetAt (List.ofFn b) ∧
          (τ = toReal Lv.Δt → toRealMat C *ᵥ x ∈ Ye.toSetAt (List.ofFn b))
    := by -- --- PROOF ---
  intro r h
  replace h : LinearSys.verifyZonoStepFloat s C
    (cert.map fun (P, L, a, σ) => Krylov.lyapunovCertificateFloat sys.A P L a σ) full budget Lv st
      = some r := h
  obtain ⟨hΔt, hD, ⟨hw₀, hfacts⟩, hgu, hFF, hSp⟩ := hL
  obtain ⟨ht, hh, hφ, hρ, hz, hΦ, hP⟩ := hinv
  set A := toRealMat sys.A with hA
  set u0v : Vec ℝ n := fun l => u0r l 0 with hu0v
  set V : Set (Vec ℝ n) := (fun β => Mr *ᵥ β) '' Set.Icc (-1) 1 with hV
  have hbdd : Bornology.IsBounded V :=
    (isCompact_Icc.image (Matrix.mulVecLin Mr).continuous_of_finiteDimensional).isBounded
  have hV0 : (0 : Vec ℝ n) ∈ V :=
    ⟨0, ⟨fun _ => by norm_num, fun _ => by norm_num⟩, Matrix.mulVec_zero _⟩
  unfold LinearSys.verifyZonoStepFloat at h
  dsimp only at h
  -- the carried zonotope and the varying input at `t + Δt`
  set E := exp (toReal Lv.Δt • A) with hE
  set wr : Vec ℝ n := Real.MatExp.expIntegral A (toReal Lv.Δt) *ᵥ u0v with hwr
  have hw : ∀ l, toReal (Lv.I.w.inf l 0) ≤ wr l ∧ wr l ≤ toReal (Lv.I.w.sup l 0) :=
    fun l => (Interval.mem_mat_iff.mp hw₀) l 0
  obtain ⟨hh', hφ', -, -, -, hres, hΦ'⟩ := LinearSys.aux_carry hs hD hw st hh hφ
  obtain ⟨hl10, hl20, hδz, hδΦ⟩ := LinearSys.aux_local hs hD hw st
  obtain ⟨hρ', hP'⟩ := LinearSys.aux_inputStep sys hs hΔt hfacts budget st ht hφ hρ hΦ hP
  -- the state at `t + Δt`
  set inp := LinearSys.step_verifyZonoInputStepFloat s Lv.I budget st with hinp
  set stc := LinearSys.step_verifyZonoCarryFloat s Lv.D Lv.r Lv.I.w st with hstc
  set st₁ : LinearSys.VerifyZonoState 𝕋 n m := { stc with P := inp.1, b := inp.2.1, ρ := inp.2.2 }
    with hst₁
  -- `x(t + τ) = e^{τA} x(t) + (∫₀^τ e^{σA} dσ) u₀`
  have hflow : ∀ τ : ℝ, 0 ≤ τ → ∀ b : Fin m → ℝ,
      exp ((t + τ) • A) *ᵥ (c₀ + G₀ *ᵥ b) + Real.MatExp.expIntegral A (t + τ) *ᵥ u0v
        = exp (τ • A) *ᵥ (exp (t • A) *ᵥ (c₀ + G₀ *ᵥ b) + Real.MatExp.expIntegral A t *ᵥ u0v)
          + Real.MatExp.expIntegral A τ *ᵥ u0v := by
    intro τ hτ b
    rw [Real.MatExp.expIntegral_add_mulVec A u0v ht hτ, Matrix.mulVec_add,
      add_smul, add_comm (t • A), Matrix.exp_add_of_commute _ _
        (((Commute.refl A).smul_left τ).smul_right t),
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_add, Matrix.mulVec_add]
    simp only [Matrix.mulVec_add]
    abel
  -- the errors at `t`, of the zonotope and of `e^{tA}`
  set err : (Fin m → ℝ) → Vec ℝ n := fun b => exp (t • A) *ᵥ (c₀ + G₀ *ᵥ b)
    + Real.MatExp.expIntegral A t *ᵥ u0v - (toRealVec st.c + toRealMat st.G *ᵥ b) with herr
  have hres₁ : ∀ b, (∀ j, |b j| ≤ 1) → ∀ i,
      |(E *ᵥ (toRealVec st.c + toRealMat st.G *ᵥ b + err b) + wr
        - (toRealVec st₁.c + toRealMat st₁.G *ᵥ b)) i| ≤ toReal st₁.h * toReal (s i) :=
    fun b hb i => hres b hb (err b) (hz b hb) i
  have hΦ₁ : ∀ a : ℝ, 0 ≤ a → ∀ x : Vec ℝ n, (∀ k, |x k| ≤ a * toReal (s k)) → ∀ i,
      |((E * exp (t • A) - toRealMat st₁.Φ) *ᵥ x) i| ≤ toReal st₁.φ * a * toReal (s i) :=
    fun a ha x hx i => hΦ' (exp (t • A)) hΦ a ha x hx i
  -- the weight: the state at `t + Δt` with the smaller carries
  split at h
  · simp at h
  rename_i st₂ hW
  -- what the weighted state keeps, and its bounds in both carries
  have hfacts₂ : st₂.c = st₁.c ∧ st₂.G = st₁.G ∧ st₂.Φ = st₁.Φ ∧ st₂.P = st₁.P ∧
      st₂.b = st₁.b ∧ st₂.ρ = st₁.ρ ∧ 0 ≤ toReal st₂.h ∧ 0 ≤ toReal st₂.φ ∧
      (∀ b, (∀ j, |b j| ≤ 1) → ∀ i,
        |(E *ᵥ (toRealVec st.c + toRealMat st.G *ᵥ b + err b) + wr
          - (toRealVec st₂.c + toRealMat st₂.G *ᵥ b)) i| ≤ toReal st₂.h * toReal (s i)) ∧
      (∀ a : ℝ, 0 ≤ a → ∀ x : Vec ℝ n, (∀ k, |x k| ≤ a * toReal (s k)) → ∀ i,
        |((E * exp (t • A) - toRealMat st₂.Φ) *ᵥ x) i| ≤ toReal st₂.φ * a * toReal (s i)) ∧
      (∀ P L a σ, (P, L, a, σ) ∈ cert → (Krylov.lyapunovCertificateFloat sys.A P L a σ).ok = true →
        0 ≤ toReal st₂.β ∧ 0 ≤ toReal st₂.ψ ∧
        (∀ b, (∀ j, |b j| ≤ 1) →
          let e := E *ᵥ (toRealVec st.c + toRealMat st.G *ᵥ b + err b) + wr
            - (toRealVec st₂.c + toRealMat st₂.G *ᵥ b)
          Real.sqrt (e ⬝ᵥ (toRealMat P *ᵥ e)) ≤ toReal st₂.β) ∧
        ∀ a : ℝ, 0 ≤ a → ∀ x : Vec ℝ n, (∀ k, |x k| ≤ a * toReal (s k)) →
          let y := (E * exp (t • A) - toRealMat st₂.Φ) *ᵥ x
          Real.sqrt (y ⬝ᵥ (toRealMat P *ᵥ y)) ≤ toReal st₂.ψ * a) := by
    unfold LinearSys.step_verifyZonoWeightedFloat at hW
    split at hW
    · -- no accepted weight: the Gershgorin state
      rename_i hnone
      simp only [Option.some.injEq] at hW
      subst hW
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, hh', hφ', hres₁, hΦ₁, fun P L a σ hc hok => ?_⟩
      exfalso
      rw [Option.filter_eq_none_iff] at hnone
      exact absurd hok (by simpa using hnone _ (Option.mem_map_of_mem _ hc))
    · rename_i cw hsome
      split at hW
      · rename_i hcap
        simp only [Option.some.injEq] at hW
        subst hW
        obtain ⟨hcm, hcok⟩ := Option.mem_filter_iff.mp hsome
        obtain ⟨⟨P, L, a₀, σ⟩, hPLa, rfl⟩ := Option.mem_map.mp hcm
        -- the weighted bounds at `t`, then the step's weighted carry
        obtain ⟨hβ0, hψ0, hνz, hνΦ⟩ := hwt P L a₀ σ hPLa hcok
        obtain ⟨-, -, -, -, -, -, h2h, h2φ, h2β, h2ψ, hwz, hwΦ⟩ :=
          LinearSys.verifyZonoStepFloat_weight sys.A P L a₀ σ rfl hcok hs hΔt.le hcap
            (LinearSys.step_verifyZonoLocalFloat s Lv.D Lv.r Lv.I.w st) st st₁ hβ0 hψ0 hl10 hl20
            hh' hφ'
        set stW := LinearSys.step_verifyZonoWeightFloat
          (Krylov.lyapunovCertificateFloat sys.A P L a₀ σ) s Lv.Δt
          (LinearSys.step_verifyZonoLocalFloat s Lv.D Lv.r Lv.I.w st) st st₁ with hstW
        -- the zonotope: `e^{AΔt} ε + δ`
        have hz₂ : ∀ b, (∀ j, |b j| ≤ 1) →
            let e := E *ᵥ (toRealVec st.c + toRealMat st.G *ᵥ b + err b) + wr
              - (toRealVec st₁.c + toRealMat st₁.G *ᵥ b)
            Real.sqrt (e ⬝ᵥ (toRealMat P *ᵥ e)) ≤ toReal stW.β * 1 ∧
              ∀ i, |e i| ≤ toReal stW.h * 1 * toReal (s i) := by
          intro b hb
          dsimp only
          obtain ⟨δ, hδ, hδe⟩ := hδz b hb
          rw [hδe (err b)]
          refine hwz 1 (err b) δ zero_le_one (by rw [mul_one]; exact hνz b hb) hδ fun i => ?_
          rw [← hδe (err b), mul_one]
          exact hres₁ b hb i
        -- `Φ`: `e^{AΔt} (e^{tA} − Φ) x + δ`
        have hΦ₂ : ∀ a : ℝ, 0 ≤ a → ∀ x : Vec ℝ n, (∀ k, |x k| ≤ a * toReal (s k)) →
            let y := (E * exp (t • A) - toRealMat st₁.Φ) *ᵥ x
            Real.sqrt (y ⬝ᵥ (toRealMat P *ᵥ y)) ≤ toReal stW.ψ * a ∧
              ∀ i, |y i| ≤ toReal stW.φ * a * toReal (s i) := by
          intro a ha x hx
          dsimp only
          obtain ⟨δ, hδ, hδe⟩ := hδΦ (exp (t • A)) a ha x hx
          rw [hδe]
          refine hwΦ a _ δ ha (hνΦ a ha x hx) hδ fun i => ?_
          rw [← hδe]
          exact hΦ₁ a ha x hx i
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, h2h, h2φ, fun b hb i => ?_, fun a ha x hx i => ?_,
          fun P' L' a' σ' hc' _ => ?_⟩
        · have := (hz₂ b hb).2 i
          rw [mul_one] at this
          exact this
        · exact (hΦ₂ a ha x hx).2 i
        · -- the certificate is the one of `cert`
          have hPLa' : (P', L', a', σ') = (P, L, a₀, σ) := by
            rw [Option.mem_def] at hc' hPLa; rw [hc'] at hPLa; exact Option.some.inj hPLa
          simp only [Prod.mk.injEq] at hPLa'
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hPLa'
          exact ⟨h2β, h2ψ, fun b hb => by have := (hz₂ b hb).1; rw [mul_one] at this; exact this,
            fun a ha x hx => (hΦ₂ a ha x hx).1⟩
      · simp at hW
  obtain ⟨hc₂, hG₂, hΦe₂, hP₂, hb₂, hρ₂, hh₂, hφ₂, hres₂, hΦ₂', hwt₂⟩ := hfacts₂
  -- the invariant at `t + Δt`: the carried zonotope, `e^{A(t + Δt)}`, the input
  have hEt : E * exp (t • A) = exp ((t + toReal Lv.Δt) • A) := by
    rw [hE, ← Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left _).smul_right t),
      ← add_smul, add_comm]
  -- `x(t + Δt)` from the carried point plus its error
  have hflowε : ∀ b, (∀ j, |b j| ≤ 1) →
      exp ((t + toReal Lv.Δt) • A) *ᵥ (c₀ + G₀ *ᵥ b)
        + Real.MatExp.expIntegral A (t + toReal Lv.Δt) *ᵥ u0v
        = E *ᵥ (toRealVec st.c + toRealMat st.G *ᵥ b + err b) + wr := by
    intro b _
    have hx : toRealVec st.c + toRealMat st.G *ᵥ b + err b
        = exp (t • A) *ᵥ (c₀ + G₀ *ᵥ b) + Real.MatExp.expIntegral A t *ᵥ u0v := by
      simp only [herr]; abel
    rw [hflow _ hΔt.le b, hx]
  have hinv' : sys.IsVerifyZonoInvariant (toRealVec s) c₀ G₀ u0v V (t + toReal Lv.Δt) st₂ := by
    refine ⟨by linarith, hh₂, hφ₂, by rw [hρ₂]; exact hρ', fun b hb i => ?_,
      fun a ha x hx i => ?_, by rw [hP₂, hb₂, hρ₂]; exact hP'⟩
    · rw [hflowε b hb]; exact hres₂ b hb i
    · rw [← hEt]; exact hΦ₂' a ha x hx i
  -- the weighted invariant at `t + Δt`
  have hwt' : sys.IsVerifyZonoWeighted cert (toRealVec s) c₀ G₀ u0v (t + toReal Lv.Δt) st₂ := by
    intro P L a σ hc hok
    obtain ⟨hβ2, hψ2, hz2, hΦ2⟩ := hwt₂ P L a σ hc hok
    refine ⟨hβ2, hψ2, fun b hb => ?_, fun a' ha x hx => ?_⟩
    · show Real.sqrt _ ≤ _
      rw [hflowε b hb]; exact hz2 b hb
    · show Real.sqrt _ ≤ _
      rw [← hEt]; exact hΦ2 a' ha x hx
  -- the zonotope at the end of the step
  have hstop : ∀ b : Fin m → ℝ, (∀ j, |b j| ≤ 1) →
      ∀ y ∈ sys.inputReach (S := ExactSet) V (t + toReal Lv.Δt),
        exp ((t + toReal Lv.Δt) • A) *ᵥ (c₀ + G₀ *ᵥ b)
          + Real.MatExp.expIntegral A (t + toReal Lv.Δt) *ᵥ u0v + y
          ∈ (LinearSys.step_verifyZonoStopFloat s st₂).toSetAt (List.ofFn b) := by
    intro b hb y hy
    obtain ⟨-, -, -, -, hz', -, hPe⟩ := hinv'
    obtain ⟨y₁, hy₁, e₁, e₂, he₁, he₂, rfl⟩ := hPe y hy
    exact LinearSys.aux_stop hs st₂ (hz' b hb) hy₁ he₁ he₂
  -- a step only propagated has no output
  by_cases hfull : full = true
  rotate_left
  · rw [if_pos (by simpa using hfull)] at h
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨hinv', hwt', by simpa using hfull, fun Z Y Ye hY => by simp at hY⟩
  rw [if_neg (by simpa using hfull)] at h
  simp only [Option.some.injEq] at h
  subst h
  refine ⟨hinv', hwt', by simpa using hfull.symm, fun Z Y Ye hY => ?_⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at hY
  obtain ⟨-, rfl, rfl⟩ := hY
  intro b hb τ hτ0 hτ1 y hy
  have hbl : ∀ β ∈ List.ofFn b, |β| ≤ 1 := by simpa [List.mem_ofFn] using hb
  refine ⟨?_, fun hτ => LinearSys.aux_map C hbl (by subst hτ; exact hstop b hb y hy)⟩
  -- the varying input at `t + τ` lies in its set at `t + Δt`
  have hy' := sys.inputReach_mono (S := ExactSet) (U := V) hbdd hV0 (by linarith)
    (by linarith : t + τ ≤ t + toReal Lv.Δt) hy
  obtain ⟨y₂, hy₂, e₁, e₂, he₁, he₂, rfl⟩ := hP' y hy'
  replace hy₂ : y₂ ∈ verifyZonoGenSet (List.map toRealVec st₂.P) := by rw [hP₂]; exact hy₂
  replace he₁ : ∀ i, |e₁ i| ≤ toReal (st₂.b i) := by rw [hb₂]; exact he₁
  replace he₂ : ∀ i, |e₂ i| ≤ toReal st₂.ρ * toReal (s i) := by rw [hρ₂]; exact he₂
  -- the decomposition of `x(t + τ)`
  set lam := τ / toReal Lv.Δt with hlam
  have hlam0 : 0 ≤ lam := div_nonneg hτ0 hΔt.le
  have hlam1 : lam ≤ 1 := (div_le_one hΔt).mpr hτ1
  set Fτ := exp (τ • A) - 1 - lam • (E - 1) with hFτ
  -- `F_τ ∈ F` and `G_τ u₀ ∈ G u₀`, the correction matrices
  have hFτm : Fτ ∈ Lv.F.toSet := hFF hfull τ hτ0 hτ1
  set gτ : Vec ℝ n := (Real.MatExp.expIntegral A τ
    - lam • Real.MatExp.expIntegral A (toReal Lv.Δt)) *ᵥ u0v with hgτ
  have hgτm : ∀ l, toReal (Lv.gu.inf l 0) ≤ gτ l ∧ gτ l ≤ toReal (Lv.gu.sup l 0) :=
    fun l => (Interval.mem_mat_iff.mp (hgu τ hτ0 hτ1)) l 0
  set z := toRealVec st.c + toRealMat st.G *ᵥ b with hzdef
  set z' := toRealVec st₂.c + toRealMat st₂.G *ᵥ b with hz'def
  set ε := exp (t • A) *ᵥ (c₀ + G₀ *ᵥ b) + Real.MatExp.expIntegral A t *ᵥ u0v - z with hε
  set R := E *ᵥ (z + ε) + wr - z' with hR
  have hRb : ∀ k, |R k| ≤ toReal st₂.h * toReal (s k) := fun k => hres₂ b hb k
  -- the curvature, from the state's matrices or from the speed, `F_τ = G_τ A`
  have hκ : LinearSys.aux_IsCurvature (match Lv.speed with
      | none => LinearSys.step_verifyCurvatureFloat Lv.F Lv.gu st
      | some S => LinearSys.step_verifySpeedCurvatureFloat S st) b (Fτ *ᵥ z + gτ) := by
    split
    · exact LinearSys.aux_curvature st hb hFτm hgτm
    · rename_i S hS
      obtain ⟨hSA, hSu, hSG⟩ := hSp S hS
      have h := LinearSys.aux_speedCurvature st hb (hSG τ hτ0 hτ1) hSu
      have hGA : (Real.MatExp.expIntegral A τ
          - lam • Real.MatExp.expIntegral A (toReal Lv.Δt)) * A = Fτ := by
        rw [sub_mul, Matrix.smul_mul, LinearSys.aux_expIntegral_mul,
          LinearSys.aux_expIntegral_mul]
      rw [hSA, Matrix.mulVec_add, Matrix.mulVec_mulVec, hGA] at h
      exact h
  have hmem := LinearSys.aux_interval hs st st₂ hh hh₂ hlam0 hlam1 hb (hz b hb) hRb hFτm hκ
    hy₂ he₁ he₂
  -- `x(t + τ)` as the set's center, spans and box
  have heq : exp ((t + τ) • A) *ᵥ (c₀ + G₀ *ᵥ b) + Real.MatExp.expIntegral A (t + τ) *ᵥ u0v
      + (y₂ + e₁ + e₂)
      = (1 - lam) • z + lam • (z' + R) + (Fτ *ᵥ z + gτ)
        + ((1 - lam) • (1 : Mat ℝ n n) + Fτ) *ᵥ ε + (y₂ + e₁ + e₂) := by
    rw [hflow τ hτ0 b]
    have hx : exp (t • A) *ᵥ (c₀ + G₀ *ᵥ b) + Real.MatExp.expIntegral A t *ᵥ u0v = z + ε := by
      rw [hε]; abel
    rw [hx, hR, hgτ, hFτ, hwr]
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_add]
    module
  rw [heq]
  exact LinearSys.aux_map C hbl hmem

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
