module

public import CORALean.ContSet.Zonotope.Float.Operations.ContainsBoxSolved
public import CORALean.ContSet.Zonotope.Float.Theorems.MemNominalSet
public import Mathlib.Analysis.Matrix.Normed
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.ContinuousPeanoBakerInputTerm
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.IntervalIntegrableMulPeanoBakerTerm
public import CORALean.ContDynamics.LinParamSys.Operations.InputSeriesFloat
public import CORALean.ContDynamics.LinParamSys.Theorems.ExistsSeriesPowerSets
public import CORALean.ContDynamics.LinParamSys.Theorems.MemSeriesPower
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.PeanoBakerMemProducts
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.PeanoBakerTsumEq
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.MemOfMemSmulClosureConvexHull
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.ExistsMulVecEqOfAbsLe
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.ExistsMulVecEqOfNormLe
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.TsumLeExpTail
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.CorrCoeffBound
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.CorrCoeffLowTightFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.FactorialDownFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.FactorialUpFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.InvFactorialBoundsFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.PowUpFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.ExponentialRemainder
public import CORALean.ContSet.Zonotope.Float.Theorems.CompactZerosExact
public import CORALean.ContSet.Zonotope.Float.Theorems.Convex
public import CORALean.ContSet.Zonotope.Float.Theorems.Basic
public import CORALean.ContSet.Zonotope.Float.Theorems.IsCompact
public import CORALean.ContSet.Zonotope.Float.Theorems.MatSmulOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.MtimesMatZonotopeOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.MtimesOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.OfEntryBoundsOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.OriginExact
public import CORALean.ContSet.Zonotope.Float.Theorems.PlusOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.ReduceGirardOuter
public import CORALean.ContSet.Interval.Float.Theorems.Basic
public import CORALean.ContSet.Interval.Float.Theorems.SmulOuter
public import CORALean.ContSet.Interval.Float.Theorems.MatPlusOuter
public import CORALean.ContSet.Interval.Real.Theorems.IsClosed
public import CORALean.ContSet.Conversion.Float.Theorems.ZonotopeIntervalContains
public import CORALean.ContSet.Conversion.Float.Theorems.ZonotopeMatIntervalContains
public import CORALean.Global.Float.SoundFloatArithmetic

@[expose] public section

/-!
# The input solution of a step lies in `LinParamSys.inputSeriesFloat`

A run of `x' = A(t) x + B u(t) + c` from `0` over a step `r`, for any integrable `A(t)` whose
products of `k` values times `r` lie in the `k`-th power of the series, at constant and at varying
parameters alike. At every time `t` of the step it is `(t/r) τ + κ + (z - τ')` with `τ, τ'` in the
constant part, `κ` in the curvature and `z` in the input solution, and at `t = r` it lies in the
input solution. The difference `z - τ'` of two points is what makes varying parameters sound.
How the powers come about is the series' own theorem.

## Inputs
* `B`, `c`, `U`, `uTrans` – inputs
* `zonoPowers`, `intPowers`, `rem` – series
* `r`, `normA` – step and norm bound
* `order` – zonotope order
* `A` – matrix signal
* `u` – input signal
* `x` – run

## Hypotheses
* `hr` – step positive
* `hA` – matrix entries integrable
* `hnorm` – norm bounded
* `hZ`, `hI` – the powers hold the products
* `hη` – at least one power
* `hrem` – remainder holds the exact box of a set of `r A`
* `hu` – input integrable
* `hU0` – origin in the input set
* `huU` – input values in the shifted set
* `hxc`, `hx` – run from the origin

## Conclusion
* the run at every time of the step, and at its end, in the computed sets
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       25-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic NormedSpace Matrix ContSet ContSetLike
open MeasureTheory Pointwise

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

omit [ToRat 𝕋] in
/-- `[a, b]` around `x` times a nonnegative `s` brackets `x s`. -/
private theorem aux_mul_mem {a x s : 𝕋} (hs : 0 ≤ toReal s) {y : ℝ} (ha : toReal a ≤ y)
    (hx : y ≤ toReal x) :
    toReal (mulDown a s) ≤ y * toReal s ∧ y * toReal s ≤ toReal (mulUp x s) := by
  exact ⟨(mulDown_le_mul _ _).trans (mul_le_mul_of_nonneg_right ha hs),
    (mul_le_mul_of_nonneg_right hx hs).trans (mul_le_mulUp _ _)⟩

omit [ToRat 𝕋] in
/-- The scaled vector zonotope holds `s` times every member. -/
private theorem aux_scale_mem (Z : Zonotope (Vec 𝕋 n)) {s : 𝕋} (hs : 0 ≤ toReal s)
    {p : Vec ℝ n} (hp : p ∈ Z.toSet) : -- --- CONCL ---
    toReal s • p ∈ (LinParamSys.step_scaleZonoFloat Z s).toSet := by -- --- PROOF ---
  obtain ⟨z, hz, e, he, rfl⟩ := hp
  obtain ⟨β, hβ, hzz⟩ := Zonotope.mem_nominalSet_iff.mp hz
  obtain rfl : z = fun i => toReal (Z.c i) + ∑ j, toReal (Z.G j i) * β j := funext hzz
  set E : Interval (Vec 𝕋 n) := ⟨fun i => mulDown (Z.I_error.inf i) s,
    fun i => mulUp (Z.I_error.sup i) s⟩ with hE
  have hsub := Zonotope.ofEntryBounds_outer
    (⟨Z.h, toReal s • fun i => toReal (Z.c i), fun j => toReal s • fun i => toReal (Z.G j i)⟩ :
      CORALean.Real.Zonotope (Vec ℝ n)) (cLo := fun i => mulDown (Z.c i) s)
    (cHi := fun i => mulUp (Z.c i) s) (GLo := fun i j => mulDown (Z.G j i) s)
    (GHi := fun i j => mulUp (Z.G j i) s) E
    (fun i => by
      show toReal (mulDown (Z.c i) s) ≤ toReal s * toReal (Z.c i)
        ∧ toReal s * toReal (Z.c i) ≤ toReal (mulUp (Z.c i) s)
      rw [mul_comm (toReal s)]
      exact aux_mul_mem hs le_rfl le_rfl)
    (fun i j => by
      show toReal (mulDown (Z.G j i) s) ≤ toReal s * toReal (Z.G j i)
        ∧ toReal s * toReal (Z.G j i) ≤ toReal (mulUp (Z.G j i) s)
      rw [mul_comm (toReal s)]
      exact aux_mul_mem hs le_rfl le_rfl)
  -- the point of the nominal zonotope and the one of the error box, both scaled
  refine hsub ?_
  rw [smul_add]
  refine Set.add_mem_add ⟨β, hβ, ?_⟩ fun i => ?_
  · funext i
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, mul_add,
      Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  · show toReal (mulDown (Z.I_error.inf i) s) ≤ toReal s * e i
      ∧ toReal s * e i ≤ toReal (mulUp (Z.I_error.sup i) s)
    have h1 : toReal (Z.I_error.inf i) ≤ e i := (he i).1
    have h2 : e i ≤ toReal (Z.I_error.sup i) := (he i).2
    rw [mul_comm]
    exact ⟨(mulDown_le_mul _ _).trans (mul_le_mul_of_nonneg_right h1 hs),
      (mul_le_mul_of_nonneg_right h2 hs).trans (mul_le_mulUp _ _)⟩

omit [ToRat 𝕋] in
/-- The reordered product holds every product of members. -/
private theorem aux_times_mem (M : Zonotope (Mat 𝕋 n n)) (V : Zonotope (Vec 𝕋 n))
    {N : Mat ℝ n n} (hN : N ∈ M.toSet) {w : Vec ℝ n} (hw : w ∈ V.toSet) : -- --- CONCL ---
    N *ᵥ w ∈ (LinParamSys.step_matZonoTimesFloat M V).toSet := by -- --- PROOF ---
  have h : N *ᵥ w ∈ (Zonotope.mtimesMatZonotope M V).toSet :=
    Zonotope.mtimesMatZonotope_outer M V (Set.mem_biUnion hN (Set.mem_image_of_mem _ hw))
  obtain ⟨z, hz, e, he, hsum⟩ := h
  obtain ⟨β, hβ, hzz⟩ := Zonotope.mem_nominalSet_iff.mp hz
  obtain rfl : z = fun i => toReal ((Zonotope.mtimesMatZonotope M V).c i)
      + ∑ j, toReal ((Zonotope.mtimesMatZonotope M V).G j i) * β j := funext hzz
  unfold LinParamSys.step_matZonoTimesFloat
  set σ : Fin (M.h * V.h) ≃ Fin (M.h * V.h) := (finCongr (Nat.mul_comm _ _)).trans
    (finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans finProdFinEquiv))
  set ε : Fin (V.h + M.h + M.h * V.h) ≃ Fin (V.h + M.h + M.h * V.h) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl _) σ).trans finSumFinEquiv)
  refine ⟨_, Zonotope.mem_nominalSet_iff.mpr ⟨fun k => β (ε k), fun k => hβ _, fun i => rfl⟩,
    e, he, ?_⟩
  refine Eq.trans ?_ hsum
  congr 1
  funext i
  congr 1
  exact Equiv.sum_comp ε fun k => toReal ((Zonotope.mtimesMatZonotope M V).G k i) * β k

omit [ToRat 𝕋] in
/-- The box zonotope holds every point within its radius. -/
private theorem aux_box_mem {b : Vec 𝕋 n} {p : Vec ℝ n} (hp : ∀ i, |p i| ≤ toReal (b i))
    : -- --- CONCL ---
    p ∈ (LinParamSys.step_boxZonoFloat b).toSet := by -- --- PROOF ---
  set axes := (List.finRange n).filter fun i => !le (b i) zero with haxes
  have hnd : axes.Nodup := (List.nodup_finRange n).filter _
  set β : Fin axes.length → ℝ := fun k => p axes[k] / toReal (b axes[k]) with hβdef
  have hβ : ∀ k, |β k| ≤ 1 := fun k => by
    have h0 : 0 ≤ toReal (b axes[k]) := (abs_nonneg _).trans (hp _)
    rw [hβdef, abs_div, abs_of_nonneg h0]
    exact div_le_one_of_le₀ (hp _) h0
  -- off the axes the radius is zero, on them one generator carries the coordinate
  have hsum : ∀ i, p i = ∑ k : Fin axes.length,
      toReal (if i = axes[k] then b i else zero) * β k := by
    intro i
    by_cases hi : i ∈ axes
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hi
      rw [Finset.sum_eq_single ⟨k, hk⟩]
      · rw [if_pos (by rfl)]
        show p axes[k] = toReal (b axes[k]) * (p axes[k] / toReal (b axes[k]))
        by_cases h0 : toReal (b axes[k]) = 0
        · rw [h0, zero_mul]
          exact abs_nonpos_iff.mp ((hp _).trans_eq h0)
        · rw [mul_div_cancel₀ _ h0]
      · rintro j - hj
        rw [if_neg, toReal_zero, zero_mul]
        exact fun h => hj (Fin.ext ((hnd.getElem_inj_iff.mp h).symm))
      · exact fun h => absurd (Finset.mem_univ _) h
    -- off the axes the radius is `0`, and so is the coordinate
    · have hle : le (b i) zero = true := by
        by_contra h
        exact hi (List.mem_filter.mpr ⟨List.mem_finRange i, by simp [h]⟩)
      have h0 := toReal_le_of_le hle
      rw [toReal_zero] at h0
      have hpi : p i = 0 := abs_nonpos_iff.mp ((hp i).trans h0)
      rw [hpi]
      refine (Finset.sum_eq_zero fun k _ => ?_).symm
      rw [if_neg, toReal_zero, zero_mul]
      exact fun h => hi (h ▸ List.getElem_mem _)
  refine ⟨p, Zonotope.mem_nominalSet_iff.mpr ⟨β, hβ, fun i => ?_⟩, 0, fun i => ?_, add_zero p⟩
  · show p i = toReal (zero : 𝕋) + ∑ k : Fin axes.length, toReal
      (if h : k.val < axes.length then (if i = axes[k] then b i else zero) else zero) * β k
    rw [toReal_zero, zero_add, hsum i]
    exact Finset.sum_congr rfl fun k _ => by rw [dif_pos k.isLt]
  · show toReal (zero : 𝕋) ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ toReal (zero : 𝕋)
    rw [toReal_zero]
    exact ⟨le_rfl, le_rfl⟩

omit [ToRat 𝕋] in
/-- The fold holds the start plus one member of every term. -/
private theorem aux_fold_mem
    (L : List (Zonotope (Vec 𝕋 n) × Interval (Mat 𝕋 n n))) : -- --- CONCL ---
    ∀ (st : Zonotope (Vec 𝕋 n) × Interval (Mat 𝕋 n n)) (p : Vec ℝ n) (N : Mat ℝ n n),
    p ∈ st.1.toSet → N ∈ st.2.toSet → ∀ (f : Fin L.length → Vec ℝ n)
    (g : Fin L.length → Mat ℝ n n), (∀ i, f i ∈ (L[i]).1.toSet) → (∀ i, g i ∈ (L[i]).2.toSet) →
    let res := L.foldl (fun st e => (Plus.plus st.1 e.1,
      (Interval.matPlus st.2 e.2).materialiseMat)) st
    p + ∑ i, f i ∈ res.1.toSet ∧ N + ∑ i, g i ∈ res.2.toSet := by -- --- PROOF ---
  induction L with
  | nil =>
    intro st p N hp hN f g _ _
    simp only [List.foldl_nil, List.length_nil, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    exact ⟨hp, hN⟩
  | cons e L ih =>
    intro st p N hp hN f g hf hg
    -- the first term joins the state of the fold
    have hp' : p + f 0 ∈ (Plus.plus st.1 e.1).toSet :=
      Plus.plus_outer st.1 e.1 (Set.add_mem_add hp (hf 0))
    have hN' : N + g 0 ∈ (Interval.matPlus st.2 e.2).materialiseMat.toSet := by
      rw [Interval.materialiseMat_eq]
      exact Interval.matPlus_outer _ _ hN (hg 0)
    have h := ih (Plus.plus st.1 e.1, (Interval.matPlus st.2 e.2).materialiseMat)
      (p + f 0) (N + g 0) hp' hN'
      (fun i => f i.succ) (fun i => g i.succ) (fun i => hf i.succ) (fun i => hg i.succ)
    change p + ∑ i : Fin (L.length + 1), f i ∈ _ ∧ N + ∑ i : Fin (L.length + 1), g i ∈ _
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc, ← add_assoc]
    exact h


omit [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] in
/-- The terms of an input are additive in the input. -/
private theorem aux_inputTerm_add {A : ℝ → Mat ℝ n n}
    (hA : ∀ i j a b, IntervalIntegrable (fun s => A s i j) volume a b) {u w : ℝ → Vec ℝ n}
    (hu : ∀ a b, IntervalIntegrable u volume a b) (hw : ∀ a b, IntervalIntegrable w volume a b)
    (k : ℕ) : -- --- CONCL ---
    ∀ s, CORALean.Real.MatExp.peanoBakerInputTerm A (fun σ => u σ + w σ) k s
      = CORALean.Real.MatExp.peanoBakerInputTerm A u k s
        + CORALean.Real.MatExp.peanoBakerInputTerm A w k s := by -- --- PROOF ---
  induction k with
  | zero => exact fun s => intervalIntegral.integral_add (hu 0 s) (hw 0 s)
  | succ k ih =>
    intro s
    simp only [CORALean.Real.MatExp.peanoBakerInputTerm, ih, Matrix.mulVec_add]
    exact intervalIntegral.integral_add
      (CORALean.Real.MatExp.intervalIntegrable_mulVec hA
        (CORALean.Real.MatExp.continuous_peanoBakerInputTerm hA hu k).continuousOn)
      (CORALean.Real.MatExp.intervalIntegrable_mulVec hA
        (CORALean.Real.MatExp.continuous_peanoBakerInputTerm hA hw k).continuousOn)

/-- A box that `containsBoxSolved` certifies lies in the zonotope. -/
private theorem aux_containsBoxSolved {Z : Zonotope (Vec 𝕋 n)} {lo hi : Vec 𝕋 n}
    (h : Zonotope.containsBoxSolved Z lo hi = true) {p : Vec ℝ n}
    (hp : ∀ i, toReal (lo i) ≤ p i ∧ p i ≤ toReal (hi i)) : -- --- CONCL ---
    p ∈ Z.toSet := by -- --- PROOF ---
  unfold Zonotope.containsBoxSolved at h
  dsimp only at h
  split at h
  · exact absurd h Bool.false_ne_true
  rename_i β _
  set b : Fin Z.h → ℚ := fun j => β.getD j.val 0
  rw [Bool.and_eq_true] at h
  obtain ⟨hb, he⟩ := h
  set s : Vec ℝ n := fun i => toReal (Z.c i) + ∑ j, toReal (Z.G j i) * (b j : ℝ) with hs
  refine ⟨s, Zonotope.mem_nominalSet_iff.mpr ⟨fun j => (b j : ℝ), fun j => ?_, fun _ => rfl⟩, p - s,
    fun i => ?_, add_sub_cancel s p⟩
  · have := of_decide_eq_true (List.all_eq_true.mp hb j (List.mem_finRange j))
    show |((b j : ℚ) : ℝ)| ≤ 1
    exact_mod_cast this
  · have h2 := of_decide_eq_true (List.all_eq_true.mp he i (List.mem_finRange i))
    have hcast : ∀ x : 𝕋, ((ToRat.toRat x : ℚ) : ℝ) = toReal x := ToRat.toReal_toRat
    have h3 := And.intro (Rat.cast_le (K := ℝ) |>.mpr h2.1) (Rat.cast_le (K := ℝ) |>.mpr h2.2)
    push_cast [hcast] at h3
    show toReal (Z.I_error.inf i) ≤ p i - s i ∧ p i - s i ≤ toReal (Z.I_error.sup i)
    exact ⟨h3.1.trans (sub_le_sub_right (hp i).1 _), (sub_le_sub_right (hp i).2 _).trans h3.2⟩


-- =======================================  MAIN THEOREM  ======================================= --

-- one proof over every `let` of the algorithm
set_option maxHeartbeats 1000000 in
theorem LinParamSys.mem_inputSeriesFloat {B : Option (Mat 𝕋 n m)} {c : Vec 𝕋 n}
    {U : Zonotope (Vec 𝕋 m)} {uTrans : Vec 𝕋 m} {zonoPowers : List (Zonotope (Mat 𝕋 n n))}
    {intPowers : List (Interval (Mat 𝕋 n n))} {rem : Interval (Mat 𝕋 n n)} {r normA : 𝕋}
    {order : ℕ} (hr : 0 < toReal r)
    {A : ℝ → Mat ℝ n n} (hA : ∀ i j a b, IntervalIntegrable (fun s => A s i j) volume a b)
    (hnorm : ∀ s, ‖A s‖ ≤ toReal normA)
    (hZ : ∀ (k : ℕ) (hk : k < zonoPowers.length) (s : List ℝ), s.length = k + 1 →
      (s.map fun σ => toReal r • A σ).prod ∈ zonoPowers[k].toSet)
    (hI : ∀ (k : ℕ) (hk : k < intPowers.length) (s : List ℝ),
      s.length = zonoPowers.length + k + 1 →
      (s.map fun σ => toReal r • A σ).prod ∈ intPowers[k].toSet)
    (hη : 1 ≤ zonoPowers.length + intPowers.length)
    (hrem : ∃ X : CORALean.Real.Interval (Mat ℝ n n), (∀ s, toReal r • A s ∈ X.toSet)
      ∧ (CORALean.Real.MatExp.exponentialRemainder X
          (zonoPowers.length + intPowers.length)).toSet ⊆ rem.toSet)
    {u : ℝ → Vec ℝ m} (hu : ∀ a b, IntervalIntegrable u volume a b)
    (hU0 : (0 : Vec ℝ m) ∈ U.toSet)
    -- the point is the zonotope at the solved `β` plus what the error box holds
    (huU : ∀ s ∈ Set.Icc 0 (toReal r), u s - (fun j => toReal (uTrans j)) ∈ U.toSet)
    {x : ℝ → Vec ℝ n} (hxc : ContinuousOn x (Set.Icc 0 (toReal r)))
    (hx : ∀ s ∈ Set.Icc 0 (toReal r), x s = ∫ σ in (0:ℝ)..s,
      (A σ *ᵥ x σ + ((B.elim 0 toRealMat) *ᵥ u σ + fun i => toReal (c i)))) : -- --- CONCL ---
    ∀ res ∈ LinParamSys.inputSeriesFloat B c U uTrans zonoPowers intPowers rem r normA order,
      (∀ t ∈ Set.Icc 0 (toReal r), ∃ τ ∈ res.trans.toSet, ∃ κ ∈ res.correction.toSet,
        ∃ τ' ∈ res.trans.toSet, ∃ z ∈ res.input.toSet,
          x t = (t / toReal r) • τ + κ + (z - τ')) ∧
      x (toReal r) ∈ res.input.toSet := by -- --- PROOF ---
  intro res hres
  set ρ := toReal r with hρ
  set a := toReal normA with ha
  set η := zonoPowers.length + intPowers.length with hηdef
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (hnorm 0)
  have hρ0 : (0 : ℝ) ∈ Set.Icc 0 ρ := ⟨le_rfl, hr.le⟩
  have hρρ : ρ ∈ Set.Icc 0 ρ := ⟨hr.le, le_rfl⟩
  set Bh : Mat ℝ n m := B.elim 0 toRealMat with hBh
  set uT : Vec ℝ m := fun j => toReal (uTrans j) with huT
  set ch : Vec ℝ n := fun i => toReal (c i) with hch
  set v : Vec ℝ n := Bh *ᵥ uT + ch with hv
  -- 1. the inputs: `B U` holds the centered part, the constant one lies between its corners
  set V : Zonotope (Vec 𝕋 n) :=
    B.elim (Zonotope.origin n) fun B => Mtimes.mtimes (ContSet := 𝒵[𝕋]) B U with hV
  -- both corners and the sets the algorithm builds
  set vLo : Vec 𝕋 n := B.elim c fun B i => addDown (dotDown (B i) uTrans) (c i) with hvLo
  set vHi : Vec 𝕋 n := B.elim c fun B i => addUp (dotUp (B i) uTrans) (c i) with hvHi
  have hBU : ∀ q ∈ U.toSet, Bh *ᵥ q ∈ V.toSet := by
    intro q hq
    cases B with
    | none =>
      show (0 : Mat ℝ n m) *ᵥ q ∈ (Zonotope.origin n : Zonotope (Vec 𝕋 n)).toSet
      rw [Matrix.zero_mulVec, Zonotope.origin_exact]
      rfl
    | some B =>
      show toRealMat B *ᵥ q ∈ (Zonotope.mtimes B U).materialise.toSet
      rw [Zonotope.materialise_eq]
      exact Zonotope.mtimes_outer B U (Set.mem_image_of_mem _ hq)
  have hV0 : (0 : Vec ℝ n) ∈ V.toSet := by simpa using hBU 0 hU0
  -- the constant input between the computed corners
  have hvmem : ∀ i, toReal (vLo i) ≤ v i ∧ v i ≤ toReal (vHi i) := by
    intro i
    cases B with
    | none =>
      have : v i = toReal (c i) := by
        rw [hv, hBh]; simp only [Option.elim, Matrix.zero_mulVec, zero_add, hch]
      rw [this]
      exact ⟨le_rfl, le_rfl⟩
    | some B =>
      have : v i = (∑ q, toReal (B i q) * toReal (uTrans q)) + toReal (c i) := rfl
      rw [this]
      exact ⟨(addDown_le_add _ _).trans (add_le_add (dotDown_le _ _) le_rfl),
        (add_le_add (le_dotUp _ _) le_rfl).trans (add_le_addUp _ _)⟩
  set w : ℝ → Vec ℝ n := fun s => Bh *ᵥ (u s - uT) with hw
  have hwV : ∀ s ∈ Set.Icc 0 ρ, w s ∈ V.toSet := fun s hs => hBU _ (huU s hs)
  have hwv : ∀ s, w s + v = Bh *ᵥ u s + ch := fun s => by
    rw [hw, hv]; simp only [Matrix.mulVec_sub]; abel
  -- as a zonotope of its box
  set vT : Zonotope (Vec 𝕋 n) := Zonotope.ofEntryBounds (h := 0) vLo vHi
    (fun _ j => j.elim0) (fun _ j => j.elim0) ⟨fun _ => zero, fun _ => zero⟩ with hvT
  have hvvT : v ∈ vT.toSet := by
    have hsub := Zonotope.ofEntryBounds_outer (⟨0, v, fun j => j.elim0⟩ :
        CORALean.Real.Zonotope (Vec ℝ n)) (cLo := vLo) (cHi := vHi) (GLo := fun _ j => j.elim0)
      (GHi := fun _ j => j.elim0) ⟨fun _ => zero, fun _ => zero⟩ hvmem (fun _ j => j.elim0)
    refine hsub ?_
    rw [← add_zero v]
    refine Set.add_mem_add ⟨0, fun j => j.elim0, by simp⟩ fun i => ?_
    show toReal (zero : 𝕋) ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ toReal (zero : 𝕋)
    rw [toReal_zero]
    exact ⟨le_rfl, le_rfl⟩
  -- 2. the centered input cut off outside the step
  set w' : ℝ → Vec ℝ n := (Set.Icc 0 ρ).indicator w with hw'
  have hw'w : ∀ s ∈ Set.Icc 0 ρ, w' s = w s := fun s hs => Set.indicator_of_mem hs w
  have hw'V : ∀ s, w' s ∈ V.toSet := fun s => by
    by_cases hs : s ∈ Set.Icc 0 ρ
    · rw [hw'w s hs]; exact hwV s hs
    · rw [hw', Set.indicator_of_notMem hs]; exact hV0
  set box := V.interval with hbox
  set bound : Vec 𝕋 n := fun i => maximum (absolute (box.inf i)) (absolute (box.sup i)) with hbound
  set b : Vec ℝ n := fun i => toReal (bound i) with hb
  have hVb : ∀ p ∈ V.toSet, ∀ i, |p i| ≤ b i := fun p hp i => by
    have h := Zonotope.interval_contains V hp i
    show |p i| ≤ toReal (maximum (absolute (box.inf i)) (absolute (box.sup i)))
    rw [toReal_maximum, toReal_absolute, toReal_absolute]
    exact abs_le_max_abs_abs h.1 h.2
  -- it is integrable: bounded by the box of `V`
  have hb0 : ∀ i, 0 ≤ b i := fun i => (abs_nonneg _).trans (hVb 0 hV0 i)
  have hw'i : ∀ a' b', IntervalIntegrable w' volume a' b' := by
    intro a' b'
    have hwm : AEStronglyMeasurable w (volume.restrict (Set.Icc 0 ρ)) := by
      have hum : AEStronglyMeasurable u (volume.restrict (Set.Icc 0 ρ)) :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hr.le).mp (hu 0 ρ)
          |>.aestronglyMeasurable
      exact (Continuous.matrix_mulVec (continuous_const (y := Bh)) (continuous_id.sub
        continuous_const)).comp_aestronglyMeasurable hum
    rw [intervalIntegrable_iff]
    refine Measure.integrableOn_of_bounded (M := ‖b‖) measure_Ioc_lt_top.ne
      ((aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr hwm)
      (Filter.Eventually.of_forall fun s => ?_)
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    exact (hVb _ (hw'V s) i).trans ((le_abs_self _).trans (norm_le_pi_norm b i))
  have hvi : ∀ a' b', IntervalIntegrable (fun _ : ℝ => v) volume a' b' := fun _ _ =>
    intervalIntegrable_const
  -- 3. the exact box of `r A`, its remainder, and the entrywise bound of `A`
  obtain ⟨X, hX, hXrem⟩ := hrem
  set Bm : Mat ℝ n n := X.absMax with hBm
  set W : Mat ℝ n n := exp Bm - CORALean.Real.MatExp.expTaylor Bm η with hW
  set Bs : Mat ℝ n n := ρ⁻¹ • Bm with hBs
  have hAB : ∀ s i j, |A s i j| ≤ Bs i j := fun s i j => by
    have h := CORALean.Real.Interval.mem_mat_iff.mp (hX s) i j
    -- `|r A| ≤ Bm`, so `|A| ≤ Bm / r`
    have h' : |ρ * A s i j| ≤ Bm i j := abs_le_max_abs_abs h.1 h.2
    rw [abs_mul, abs_of_pos hr] at h'
    show |A s i j| ≤ ρ⁻¹ * Bm i j
    rw [inv_mul_eq_div, le_div_iff₀ hr, mul_comm]
    exact h'
  have hBm0 : ∀ i j, 0 ≤ Bm i j := fun i j =>
    le_max_of_le_left (abs_nonneg _)
  have hrem : ∀ N : Mat ℝ n n, (∀ i j, |N i j| ≤ W i j) → N ∈ rem.toSet := fun N hN => by
    refine hXrem (CORALean.Real.Interval.mem_mat_iff.mpr fun i j => ?_)
    have h := abs_le.mp (hN i j)
    show (0 : Mat ℝ n n) i j - W i j ≤ N i j ∧ N i j ≤ (0 : Mat ℝ n n) i j + W i j
    rw [Matrix.zero_apply, zero_sub, zero_add]
    exact h
  -- 4. the terms of an input within `ν`, under the exponential series of `Bm` at `ρ ν`
  have hterm : ∀ {g : ℝ → Vec ℝ n}, (∀ a' b', IntervalIntegrable g volume a' b') →
      ∀ {ν : Vec ℝ n} {t : ℝ}, t ∈ Set.Icc 0 ρ → (∀ s ∈ Set.Icc 0 t, ∀ j, |g s j| ≤ ν j) →
      (∀ j, 0 ≤ ν j) → ∀ k i, |CORALean.Real.MatExp.peanoBakerInputTerm A g k t i|
        ≤ (((Nat.factorial k : ℝ)⁻¹ • Bm ^ k) *ᵥ (ρ • ν)) i := by
    intro g hg ν t ht hgν hν0 k i
    refine ((CORALean.Real.MatExp.abs_peanoBakerTerm_mulVec_le hA hAB).2 hg hgν k t
      ⟨ht.1, le_rfl⟩ i).trans ?_
    have hP : 0 ≤ (Bm ^ k *ᵥ ν) i := by
      show 0 ≤ ∑ j, (Bm ^ k) i j * ν j
      exact Finset.sum_nonneg fun j _ => mul_nonneg (Matrix.pow_apply_nonneg hBm0 k i j) (hν0 j)
    -- `t^{k+1}/r^k` is at most `r`
    have hfac : t ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) * (ρ⁻¹) ^ k
        ≤ (Nat.factorial k : ℝ)⁻¹ * ρ := by
      have h1 : t ^ (k + 1) * (ρ⁻¹) ^ k ≤ ρ := by
        refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1 ht.2 _)
          (by positivity)).trans_eq ?_
        rw [pow_succ', mul_assoc, ← mul_pow, mul_inv_cancel₀ hr.ne', one_pow, mul_one]
      rw [div_mul_eq_mul_div, inv_mul_eq_div]
      refine (div_le_div_of_nonneg_right h1 (by positivity)).trans ?_
      exact div_le_div_of_nonneg_left hr.le (by positivity)
        (Nat.cast_le.mpr (Nat.factorial_le (by omega)))
    rw [hBs, smul_pow, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hfac hP
  have htail : ∀ {g : ℝ → Vec ℝ n}, (∀ a' b', IntervalIntegrable g volume a' b') →
      ∀ {y : Vec ℝ n} {t : ℝ}, t ∈ Set.Icc 0 ρ → (∀ s ∈ Set.Icc 0 t, ∀ j, ρ * |g s j| ≤ |y j|) →
      Summable (fun k => CORALean.Real.MatExp.peanoBakerInputTerm A g k t) ∧
        ∃ N ∈ rem.toSet, (∀ i j, |N i j| ≤ W i j) ∧
          N *ᵥ y = ∑' k, CORALean.Real.MatExp.peanoBakerInputTerm A g (k + (η + 1)) t := by
    -- the bound `|y|/r` of the input, `r` of which is `y`
    intro g hg y t ht hgy
    set ν : Vec ℝ n := fun j => |y j| / ρ with hν
    have hgν : ∀ s ∈ Set.Icc 0 t, ∀ j, |g s j| ≤ ν j := fun s hs j => by
      rw [hν, le_div_iff₀ hr, mul_comm]
      exact hgy s hs j
    have hρν : (ρ • ν) = fun j => |y j| := funext fun j => mul_div_cancel₀ _ hr.ne'
    have h := CORALean.Real.MatExp.abs_tsum_le_exp_sub_expTaylor Bm (ρ • ν)
      (hterm hg ht hgν fun j => div_nonneg (abs_nonneg _) hr.le) η
    rw [hρν] at h
    -- `W` is nonnegative, a tail of nonnegative powers
    have hW0 : ∀ i j, 0 ≤ W i j := fun i j => by
      have h' := (CORALean.Real.MatExp.abs_tsum_le_exp_sub_expTaylor Bm (Pi.single j 1)
        (f := fun _ => 0) (fun k i => by
          rw [Pi.zero_apply, abs_zero, Matrix.mulVec_single_one]
          exact mul_nonneg (by positivity) (Matrix.pow_apply_nonneg hBm0 k i j)) η).2 i
      rw [tsum_zero, Pi.zero_apply, abs_zero, Matrix.mulVec_single_one] at h'
      exact h'
    obtain ⟨N, hN, hNy⟩ := CORALean.Real.exists_mulVec_eq_of_abs_le hW0 h.2
    exact ⟨h.1, N, hrem N hN, hN, hNy⟩
  -- 5. the run is the series of its two inputs
  have hxa : ∀ s i j, |A s i j| ≤ a := fun s i j => by
    have h1 : ‖A s *ᵥ Pi.single j 1‖ ≤ a := by
      refine (Matrix.linfty_opNorm_mulVec _ _).trans ?_
      rw [Pi.norm_single, norm_one, mul_one]
      exact hnorm s
    rw [Matrix.mulVec_single_one] at h1
    exact (norm_le_pi_norm (fun k => A s k j) i).trans h1
  set Ab : CORALean.Real.Interval (Mat ℝ n n) := ⟨fun _ _ => -a, fun _ _ => a⟩ with hAbdef
  have hAb : ∀ s, A s ∈ Ab.toSet := fun s =>
    CORALean.Real.Interval.mem_mat_iff.mpr fun i j => abs_le.mp (hxa s i j)
  have hx0 : x 0 = 0 := by rw [hx 0 hρ0, intervalIntegral.integral_same]
  have hrun : ∀ t ∈ Set.Icc 0 ρ, x t
      = ∑' k, CORALean.Real.MatExp.peanoBakerInputTerm A w' k t
        + ∑' k, CORALean.Real.MatExp.peanoBakerInputTerm A (fun _ => v) k t := by
    intro t ht
    have hsub : Set.Icc 0 t ⊆ Set.Icc 0 ρ := Set.Icc_subset_Icc le_rfl ht.2
    have hgi : ∀ a' b', IntervalIntegrable (fun s => w' s + v) volume a' b' := fun a' b' =>
      (hw'i a' b').add (hvi a' b')
    -- the integral equation of the run with the cut input
    have hxeq : ∀ s ∈ Set.Icc 0 t, x s = x 0 + ∫ σ in (0:ℝ)..s, (A σ *ᵥ x σ + (w' σ + v)) := by
      intro s hs
      rw [hx0, zero_add, hx s (hsub hs)]
      refine intervalIntegral.integral_congr fun σ hσ => ?_
      rw [Set.uIcc_of_le hs.1] at hσ
      simp only [hw'w σ (hsub ⟨hσ.1, hσ.2.trans hs.2⟩), hwv]
    have hν : ∀ s ∈ Set.Icc 0 t, ‖w' s + v‖ ≤ ‖b‖ + ‖v‖ := fun s _ => by
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
      exact (hVb _ (hw'V s) i).trans ((le_abs_self _).trans (norm_le_pi_norm b i))
    have h := (CORALean.Real.MatExp.peanoBaker_tsum_eq hA hAb hgi ht.1 (hxc.mono hsub) hxeq hν).2.2
    simp only [hx0, Matrix.mulVec_zero, tsum_zero, zero_add] at h
    -- each of the two series is summable
    have hsw : Summable fun k => CORALean.Real.MatExp.peanoBakerInputTerm A w' k t :=
      (htail hw'i (y := ρ • b) ht fun s _ j => by
        rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr]
        exact mul_le_mul_of_nonneg_left ((hVb _ (hw'V s) j).trans (le_abs_self _)) hr.le).1
    have hsv : Summable fun k => CORALean.Real.MatExp.peanoBakerInputTerm A (fun _ => v) k t :=
      (htail hvi (y := ρ • v) ht fun s _ j => by
        rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr]).1
    rw [h, ← hsw.tsum_add hsv]
    exact tsum_congr fun k => aux_inputTerm_add hA hw'i hvi k t
  -- 6. the sets of the series, as the algorithm builds them
  unfold LinParamSys.inputSeriesFloat at hres
  dsimp only at hres
  rw [Option.mem_def] at hres
  simp only [← hηdef, ← hV, ← hvLo, ← hvHi, ← hvT, ← hbox, ← hbound] at hres
  set weight : ℕ → 𝕋 × 𝕋 := fun i =>
    (divDown r (MatExp.factorialUp (i + 1)), divUp r (MatExp.factorialDown (i + 1))) with hweight
  -- the terms and the fold, named as in the algorithm
  set zonoTerms := zonoPowers.zipIdx.map fun e =>
    let wt := weight (e.2 + 1)
    let T := Zonotope.matSmul wt.1 wt.2 e.1
    (LinParamSys.step_matZonoTimesFloat T V, T.matInterval.materialiseMat) with hzT
  set intTerms := intPowers.zipIdx.map fun e =>
    let wt := weight (e.2 + zonoPowers.length + 1)
    let T := (Interval.smul wt.1 wt.2 e.1).materialiseMat
    (Mtimes.mtimes (𝕄 := ℐ[𝕋]) (ContSet := 𝒵[𝕋]) T V, T) with hiT
  set start : Interval (Mat 𝕋 n n) :=
    ⟨fun i j => mulDown (if i = j then one else zero) r,
      fun i j => mulUp (if i = j then one else zero) r⟩ with hstart
  set L := zonoTerms ++ intTerms with hLdef
  set series := L.foldl (fun st e => (Plus.plus st.1 e.1,
      (Interval.matPlus st.2 e.2).materialiseMat))
    (LinParamSys.step_scaleZonoFloat V r, start) with hseries
  have hLlen : L.length = η := by
    simp only [hLdef, hzT, hiT, List.length_append, List.length_map, List.length_zipIdx, hηdef]
  -- the weight of the `i`-th power
  have hwt : ∀ i, toReal (weight i).1 ≤ ρ / (Nat.factorial (i + 1) : ℝ)
      ∧ ρ / (Nat.factorial (i + 1) : ℝ) ≤ toReal (weight i).2 := by
    intro i
    have hf : (0 : ℝ) < Nat.factorial (i + 1) := by positivity
    have hup := MatExp.factorial_le_factorialUp (𝕋 := 𝕋) (i + 1)
    have hdn := MatExp.factorialDown_mem (𝕋 := 𝕋) (i + 1)
    constructor
    · exact (divDown_le_div _ _ (hf.trans_le hup)).trans
        (div_le_div_of_nonneg_left hr.le hf hup)
    · have h1 := one_pos.trans_le hdn.1
      exact (div_le_div_of_nonneg_left hr.le h1 hdn.2).trans (div_le_divUp _ _ h1)
  -- the sets `P k` of the powers, with the norm ball
  obtain ⟨Pow, hPowcl, hPow0, hPowZ, hPowI, hPowmem⟩ :=
    LinParamSys.exists_seriesPowerSets zonoPowers intPowers
  set rad : ℕ → ℝ := fun k => if k = 0 then ‖(1 : Mat ℝ n n)‖ else (ρ * a) ^ k with hrad
  set P : ℕ → Set (Mat ℝ n n) := fun k => Pow k ∩ Metric.closedBall 0 (rad k) with hPdef
  have hPc : ∀ k, Convex ℝ (P k) ∧ IsCompact (P k) := fun k =>
    ⟨(hPowcl k).1.inter (convex_closedBall _ _),
      (isCompact_closedBall _ _).inter_left (hPowcl k).2⟩
  -- a product of `k` factors of norm at most `r a`
  have hprod : ∀ (s : List ℝ), s ≠ [] → ‖(s.map fun σ => ρ • A σ).prod‖ ≤ (ρ * a) ^ s.length := by
    intro s hs
    refine (List.norm_prod_le' (by simpa using hs)).trans ?_
    rw [List.map_map, ← List.prod_replicate]
    have : (List.replicate s.length (ρ * a)) = s.map fun _ => ρ * a := by
      rw [List.map_const']
    rw [this]
    refine List.prod_map_le_prod_map₀ _ _ (fun _ _ => norm_nonneg _) fun σ _ => ?_
    rw [Function.comp_apply, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_mul_of_nonneg_left (hnorm σ) hr.le
  have hPmem : ∀ k ≤ η, ∀ s : List ℝ, s.length = k → (s.map fun σ => ρ • A σ).prod ∈ P k := by
    intro k hk s hs
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [List.length_eq_zero_iff] at hs
      subst hs
      exact ⟨by rw [hPow0]; rfl, mem_closedBall_zero_iff.mpr (by simp [hrad])⟩
    -- the product lies in the set of the power and in the ball
    refine ⟨hPowmem (fun σ => ρ • A σ) hZ hI k hk0 hk s hs,
      mem_closedBall_zero_iff.mpr ((hprod s ?_).trans
        (by rw [hs, hrad]; exact le_of_eq (if_neg hk0.ne').symm))⟩
    rintro rfl
    simp only [List.length_nil] at hs
    omega
  -- the `k`-th term set holds the weighted products
  set T : ℕ → Zonotope (Vec 𝕋 n) := fun k =>
    if h : 0 < k ∧ k - 1 < L.length then (L[k - 1]'h.2).1 else LinParamSys.step_scaleZonoFloat V r
    with hTdef
  set J : ℕ → Interval (Mat 𝕋 n n) := fun k =>
    if h : 0 < k ∧ k - 1 < L.length then (L[k - 1]'h.2).2 else start with hJdef
  have hTJ : ∀ i < η, ∀ N ∈ Pow (i + 1),
      (∀ p ∈ V.toSet, (ρ / (Nat.factorial (i + 2) : ℝ)) • (N *ᵥ p) ∈ (T (i + 1)).toSet)
      ∧ (ρ / (Nat.factorial (i + 2) : ℝ)) • N ∈ (J (i + 1)).toSet := by
    -- the `i`-th entry of the list is the term of order `i + 1`
    intro i hi N hN
    have hiL : i < L.length := hLlen ▸ hi
    have hTi : T (i + 1) = L[i].1 := dif_pos ⟨Nat.succ_pos _, hiL⟩
    have hJi : J (i + 1) = L[i].2 := dif_pos ⟨Nat.succ_pos _, hiL⟩
    rw [hTi, hJi]
    have hw1 := hwt (i + 1)
    have hzl : zonoTerms.length = zonoPowers.length := by
      rw [hzT, List.length_map, List.length_zipIdx]
    rcases Nat.lt_or_ge i zonoPowers.length with h | h
    · have hL : L[i] = zonoTerms[i]'(hzl ▸ h) := List.getElem_append_left (hzl ▸ h)
      simp only [hL, hzT, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
      rw [hPowZ i h] at hN
      have hmem := Zonotope.matSmul_outer hw1.1 hw1.2 _ hN
      refine ⟨fun p hp => ?_, ?_⟩
      · rw [← Matrix.smul_mulVec]
        exact aux_times_mem _ _ hmem hp
      · rw [Interval.materialiseMat_eq]
        exact Zonotope.matInterval_contains _ hmem
    -- an interval power
    · have h' : i - zonoPowers.length < intPowers.length := by omega
      have hL : L[i] = intTerms[i - zonoTerms.length]'(by
          rw [hzl, hiT, List.length_map, List.length_zipIdx]; exact h') :=
        List.getElem_append_right (by omega)
      simp only [hL, hiT, List.getElem_map, List.getElem_zipIdx, Nat.zero_add, hzl]
      have hidx : i - zonoPowers.length + zonoPowers.length + 1 = i + 1 := by omega
      rw [hidx]
      rw [show i + 1 = zonoPowers.length + (i - zonoPowers.length) + 1 by omega,
        hPowI _ h'] at hN
      have hmem : (ρ / (Nat.factorial (i + 2) : ℝ)) • N
          ∈ (Interval.smul (weight (i + 1)).1 (weight (i + 1)).2
            (intPowers[i - zonoPowers.length]'h')).materialiseMat.toSet := by
        rw [Interval.materialiseMat_eq]
        exact Interval.smul_outer hw1.1 hw1.2 _ hN
      refine ⟨fun p hp => ?_, hmem⟩
      -- the term applies it to `V`
      rw [← Matrix.smul_mulVec]
      exact Mtimes.mtimes_outer (𝕄 := ℐ[𝕋]) (ContSet := 𝒵[𝕋]) _ V
        (Set.mem_biUnion hmem (Set.mem_image_of_mem _ hp))
  have hT : ∀ k ≤ η, ∀ N ∈ P k,
      (∀ p ∈ V.toSet, (ρ / (Nat.factorial (k + 1) : ℝ)) • (N *ᵥ p) ∈ (T k).toSet)
      ∧ (ρ / (Nat.factorial (k + 1) : ℝ)) • N ∈ (J k).toSet := by
    intro k hk N hN
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · have hN1 : N = 1 := by
        have h := hN.1
        rwa [hPow0] at h
      -- order `0`: the scaled `V` and `r I`
      have h0 : ¬ (0 < 0 ∧ 0 - 1 < L.length) := fun h => lt_irrefl _ h.1
      have hT0 : T 0 = LinParamSys.step_scaleZonoFloat V r := dif_neg h0
      have hJ0 : J 0 = start := dif_neg h0
      rw [hN1, hT0, hJ0, zero_add, Nat.factorial_one, Nat.cast_one, div_one]
      refine ⟨fun p hp => by rw [Matrix.one_mulVec]; exact aux_scale_mem V hr.le hp,
        CORALean.Real.Interval.mem_mat_iff.mpr fun i j => ?_⟩
      have h1 : (ρ • (1 : Mat ℝ n n)) i j
          = toReal (if i = j then (one : 𝕋) else zero) * toReal r := by
        rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_comm, ← hρ]
        split_ifs <;> simp [toReal_one, toReal_zero]
      show toReal (mulDown (if i = j then (one : 𝕋) else zero) r) ≤ (ρ • (1 : Mat ℝ n n)) i j
        ∧ (ρ • (1 : Mat ℝ n n)) i j ≤ toReal (mulUp (if i = j then (one : 𝕋) else zero) r)
      rw [h1]
      exact ⟨mulDown_le_mul _ _, mul_le_mulUp _ _⟩
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_one.mpr hk0
      exact hTJ i (by omega) N hN.1
  -- 7. the sums of members of the term sets
  set remR := (Interval.smul r r rem).materialiseMat with hremR
  set inputSet := Plus.plus series.1 (Mtimes.mtimes (𝕄 := ℐ[𝕋]) (ContSet := 𝒵[𝕋]) remR
    (LinParamSys.step_boxZonoFloat bound)) with hinputSet
  set integral := (Interval.matPlus series.2 remR).materialiseMat with hintegral
  set trans := (Mtimes.mtimes (𝕄 := ℐ[𝕋]) (ContSet := 𝒵[𝕋]) integral vT).compactZeros with htrans
  set input := Zonotope.reduceGirard (Plus.plus inputSet.compactZeros trans) order with hinput
  -- the fold holds one member of every term set
  have hfold : ∀ (y : ℕ → Vec ℝ n) (M : ℕ → Mat ℝ n n), (∀ k ≤ η, y k ∈ (T k).toSet) →
      (∀ k ≤ η, M k ∈ (J k).toSet) → ∑ k ∈ Finset.range (η + 1), y k ∈ series.1.toSet
        ∧ ∑ k ∈ Finset.range (η + 1), M k ∈ series.2.toSet := by
    intro y M hy hM
    have h0 : ¬ (0 < 0 ∧ 0 - 1 < L.length) := fun h => lt_irrefl _ h.1
    have hT0 : T 0 = LinParamSys.step_scaleZonoFloat V r := dif_neg h0
    have hJ0 : J 0 = start := dif_neg h0
    have h := aux_fold_mem L (LinParamSys.step_scaleZonoFloat V r, start) (y 0) (M 0)
      (hT0 ▸ hy 0 (Nat.zero_le _)) (hJ0 ▸ hM 0 (Nat.zero_le _))
      (fun i => y (i.val + 1)) (fun i => M (i.val + 1))
      (fun i => by
        have hTi : T (i.val + 1) = L[i].1 := dif_pos ⟨Nat.succ_pos _, i.isLt⟩
        exact hTi ▸ hy _ (hLlen ▸ i.isLt))
      (fun i => by
        have hJi : J (i.val + 1) = L[i].2 := dif_pos ⟨Nat.succ_pos _, i.isLt⟩
        exact hJi ▸ hM _ (hLlen ▸ i.isLt))
    -- the sum split at the start, as the fold has it
    rw [Finset.sum_range_succ', Finset.sum_range_succ', add_comm, add_comm _ (M 0), ← hLlen,
      ← Fin.sum_univ_eq_sum_range (fun i => y (i + 1)),
      ← Fin.sum_univ_eq_sum_range (fun i => M (i + 1))]
    exact h
  have hremRmem : ∀ N ∈ rem.toSet, ρ • N ∈ remR.toSet := fun N hN => by
    rw [hremR, Interval.materialiseMat_eq]
    exact Interval.smul_outer le_rfl le_rfl _ hN
  -- the integral and the constant part
  have htransmem : ∀ M ∈ series.2.toSet, ∀ N ∈ rem.toSet,
      (M + ρ • N) *ᵥ v ∈ trans.toSet := by
    intro M hM N hN
    rw [htrans, Zonotope.compactZeros_exact]
    refine Mtimes.mtimes_outer (𝕄 := ℐ[𝕋]) (ContSet := 𝒵[𝕋]) _ vT
      (Set.mem_biUnion ?_ (Set.mem_image_of_mem _ hvvT))
    show _ ∈ integral.toSet
    rw [hintegral, Interval.materialiseMat_eq]
    exact Interval.matPlus_outer _ _ hM (hremRmem N hN)
  -- the input set, joined with the constant part and reduced
  have hinputmem : ∀ p ∈ series.1.toSet, ∀ N ∈ rem.toSet, ∀ τ ∈ trans.toSet,
      p + N *ᵥ (ρ • b) + τ ∈ input.toSet := by
    intro p hp N hN τ hτ
    have h1 : p + N *ᵥ (ρ • b) ∈ inputSet.compactZeros.toSet := by
      rw [Zonotope.compactZeros_exact]
      refine Plus.plus_outer series.1 (Mtimes.mtimes (𝕄 := ℐ[𝕋]) (ContSet := 𝒵[𝕋]) remR
        (LinParamSys.step_boxZonoFloat bound)) (Set.add_mem_add hp ?_)
      rw [Matrix.mulVec_smul, ← Matrix.smul_mulVec]
      refine Mtimes.mtimes_outer (𝕄 := ℐ[𝕋]) (ContSet := 𝒵[𝕋]) _ _
        (Set.mem_biUnion (hremRmem N hN) (Set.mem_image_of_mem _ (aux_box_mem fun i => ?_)))
      rw [abs_of_nonneg (hb0 i)]
    have h2 : p + N *ᵥ (ρ • b) + τ ∈ (Plus.plus inputSet.compactZeros trans).toSet :=
      Plus.plus_outer inputSet.compactZeros trans (Set.add_mem_add h1 hτ)
    exact Zonotope.reduceGirard_outer _ _ h2
  -- 8. the terms at a time of the step: `θ^{k+1}` times a member of the term set
  have hPne : ∀ k ≤ η, (P k).Nonempty := fun k hk =>
    ⟨_, hPmem k hk (List.replicate k 0) (List.length_replicate ..)⟩
  have hT0mem : ∀ k ≤ η, (0 : Vec ℝ n) ∈ (T k).toSet := fun k hk => by
    obtain ⟨N, hN⟩ := hPne k hk
    have h := (hT k hk N hN).1 0 hV0
    rwa [Matrix.mulVec_zero, smul_zero] at h
  have hsplit : ∀ t ∈ Set.Icc 0 ρ, ∃ (y : ℕ → Vec ℝ n) (N : ℕ → Mat ℝ n n) (Nw Nv : Mat ℝ n n),
      (∀ k ≤ η, y k ∈ (T k).toSet) ∧ (∀ k ≤ η, N k ∈ P k) ∧ Nw ∈ rem.toSet ∧ Nv ∈ rem.toSet ∧
      (∀ i j, 0 ≤ W i j) ∧
      Nv *ᵥ (ρ • v) = ∑' k, CORALean.Real.MatExp.peanoBakerInputTerm A (fun _ => v)
        (k + (η + 1)) t ∧
      x t = (∑ k ∈ Finset.range (η + 1), (t / ρ) ^ (k + 1) • y k + Nw *ᵥ (ρ • b))
        + (∑ k ∈ Finset.range (η + 1),
            (t / ρ) ^ (k + 1) • ((ρ / (Nat.factorial (k + 1) : ℝ)) • (N k *ᵥ v))
          + Nv *ᵥ (ρ • v)) := by
    -- the scale of a term at `t` against the one at the end
    intro t ht
    have hfac : ∀ k : ℕ, t ^ (k + 1) / (Nat.factorial (k + 1) * ρ ^ k)
        = (t / ρ) ^ (k + 1) * (ρ / (Nat.factorial (k + 1) : ℝ)) := fun k => by
      have := hr.ne'
      rw [div_pow, pow_succ ρ k]
      field_simp
    -- one order: a member of the term set for the centered input, a product for the constant one
    have hk : ∀ k, k ≤ η → ∃ y ∈ (T k).toSet, ∃ N ∈ P k,
        CORALean.Real.MatExp.peanoBakerInputTerm A w' k t = (t / ρ) ^ (k + 1) • y ∧
        CORALean.Real.MatExp.peanoBakerInputTerm A (fun _ => v) k t
          = (t / ρ) ^ (k + 1) • ((ρ / (Nat.factorial (k + 1) : ℝ)) • (N *ᵥ v)) := by
      intro k hk
      have hpb := CORALean.Real.MatExp.peanoBaker_mem_products hA hnorm hr (hPc k).1
        (hPc k).2.isClosed k (hPmem k hk)
      have hc : (0 : ℝ) < ρ / (Nat.factorial (k + 1) : ℝ) := div_pos hr (by positivity)
      obtain ⟨g, hg, hgeq⟩ := hpb.2 hw'i (U := V.toSet) ht.1 fun s _ => hw'V s
      have hy : (ρ / (Nat.factorial (k + 1) : ℝ)) • g ∈ (T k).toSet := by
        refine CORALean.Real.MatExp.mem_of_mem_smul_closure_convexHull
          (Zonotope.convex_toSet _) (Zonotope.isCompact_toSet _).isClosed hc hc.le le_rfl ?_
          (Or.inl rfl) (Set.smul_mem_smul_set hg)
        rintro _ ⟨N, hN, p, hp, rfl⟩
        exact (hT k hk N hN).1 p hp
      -- the constant input has one value, so the hull is the image of `P k`
      obtain ⟨g', hg', hgeq'⟩ := hpb.2 hvi (U := {v}) ht.1 fun s _ => rfl
      have himg : g' ∈ (fun N : Mat ℝ n n => N *ᵥ v) '' P k := by
        refine closure_minimal (convexHull_min ?_ ?_) ?_ hg'
        · rintro _ ⟨N, hN, p, rfl, rfl⟩
          exact Set.mem_image_of_mem _ hN
        · exact (hPc k).1.linear_image ((Matrix.mulVecBilin ℝ ℝ).flip v)
        · exact ((hPc k).2.image (Continuous.matrix_mulVec continuous_id continuous_const)).isClosed
      obtain ⟨N, hN, rfl⟩ := himg
      refine ⟨_, hy, N, hN, ?_, ?_⟩
      · rw [smul_smul, ← hfac]; exact hgeq.symm
      · rw [smul_smul, ← hfac]; exact hgeq'.symm
    have hk' : ∀ k, ∃ y : Vec ℝ n, ∃ N : Mat ℝ n n, k ≤ η → y ∈ (T k).toSet ∧ N ∈ P k ∧
        CORALean.Real.MatExp.peanoBakerInputTerm A w' k t = (t / ρ) ^ (k + 1) • y ∧
        CORALean.Real.MatExp.peanoBakerInputTerm A (fun _ => v) k t
          = (t / ρ) ^ (k + 1) • ((ρ / (Nat.factorial (k + 1) : ℝ)) • (N *ᵥ v)) := fun k => by
      by_cases h : k ≤ η
      · obtain ⟨y, hy, N, hN, h1, h2⟩ := hk k h
        exact ⟨y, N, fun _ => ⟨hy, hN, h1, h2⟩⟩
      · exact ⟨0, 0, fun h' => absurd h' h⟩
    choose y N hyN using hk'
    -- both tails as matrices of the remainder
    obtain ⟨hsw, Nw, hNw, -, hNwe⟩ := htail hw'i (y := ρ • b) ht fun s _ j => by
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr]
      exact mul_le_mul_of_nonneg_left ((hVb _ (hw'V s) j).trans (le_abs_self _)) hr.le
    obtain ⟨hsv, Nv, hNv, hNvW, hNve⟩ := htail hvi (y := ρ • v) ht fun s _ j => by
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr]
    refine ⟨y, N, Nw, Nv, fun k h => (hyN k h).1, fun k h => (hyN k h).2.1, hNw, hNv,
      fun i j => (abs_nonneg _).trans (hNvW i j), hNve, ?_⟩
    rw [hrun t ht, ← hsw.sum_add_tsum_nat_add (η + 1), ← hsv.sum_add_tsum_nat_add (η + 1),
      ← hNwe, ← hNve]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun k hk =>
        (hyN k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).2.2.1
    · congr 1
      exact Finset.sum_congr rfl fun k hk =>
        (hyN k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).2.2.2
  -- the constant part: every weighted product of `P k`, and a remainder
  have htau : ∀ N : ℕ → Mat ℝ n n, (∀ k ≤ η, N k ∈ P k) → ∀ N' ∈ rem.toSet,
      ∑ k ∈ Finset.range (η + 1), (ρ / (Nat.factorial (k + 1) : ℝ)) • (N k *ᵥ v)
        + N' *ᵥ (ρ • v) ∈ trans.toSet := by
    -- from the fold at the zero vectors
    intro N hN N' hN'
    have h := htransmem _ (hfold (fun _ => 0)
      (fun k => (ρ / (Nat.factorial (k + 1) : ℝ)) • N k) hT0mem
      (fun k hk => (hT k hk _ (hN k hk)).2)).2 N' hN'
    rw [Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec] at h
    simp only [Matrix.smul_mulVec] at h
    rwa [Matrix.mulVec_smul]
  -- 9. at the end of the step
  have hend : ∀ res' : LinParamSys.InputSeries 𝕋 n, res'.input = input →
      x ρ ∈ res'.input.toSet := by
    intro res' hres'
    obtain ⟨y, N, Nw, Nv, hy, hN, hNw, hNv, -, -, hxt⟩ := hsplit ρ hρρ
    simp only [div_self hr.ne', one_pow, one_smul] at hxt
    rw [hres', hxt]
    exact hinputmem _ (hfold y (fun k => (ρ / (Nat.factorial (k + 1) : ℝ)) • N k) hy
      (fun k hk => (hT k hk _ (hN k hk)).2)).1 Nw hNw _ (htau N hN Nv hNv)
  have h0rem : ∀ (W0 : ∀ i j, 0 ≤ W i j), (0 : Mat ℝ n n) ∈ rem.toSet := fun W0 =>
    hrem 0 fun i j => by rw [Matrix.zero_apply, abs_zero]; exact W0 i j
  have hθ : ∀ t ∈ Set.Icc 0 ρ, 0 ≤ t / ρ ∧ t / ρ ≤ 1 := fun t ht =>
    ⟨div_nonneg ht.1 hr.le, (div_le_one hr).mpr ht.2⟩
  set vb : 𝕋 := if le normA FloatOps.zero then zero else divUp
    (divUp (mulUp (MatExp.powUp (η + 1) normA) (MatExp.powUp (η + 1) r))
      (mulDown (MatExp.factorialDown (η + 1))
        (subDown one (divUp (mulUp normA r) (nsmulDown (η + 2) one))))) normA with hvb
  split_ifs at hres with hholds hcond
  · -- 10. the constant input cancelled: no curvature
    have hres' := (Option.some.inj hres).symm
    subst hres'
    refine ⟨fun t ht => ?_, hend _ rfl⟩
    obtain ⟨y, N, Nw, Nv, hy, hN, hNw, hNv, hW0, -, hxt⟩ := hsplit t ht
    set θ := t / ρ with hθdef
    obtain ⟨hθ0, hθ1⟩ := hθ t ht
    have hneg : -v ∈ V.toSet := by
      refine aux_containsBoxSolved hholds fun i => ?_
      show toReal (neg (vHi i)) ≤ (-v) i ∧ (-v) i ≤ toReal (neg (vLo i))
      rw [toReal_neg, toReal_neg]
      exact ⟨neg_le_neg (hvmem i).2, neg_le_neg (hvmem i).1⟩
    set cv : ℕ → Vec ℝ n := fun k => (ρ / (Nat.factorial (k + 1) : ℝ)) • (N k *ᵥ v) with hcv
    set τ := ∑ k ∈ Finset.range (η + 1), cv k + (0 : Mat ℝ n n) *ᵥ (ρ • v) with hτ
    have hτm : τ ∈ trans.toSet := htau N hN 0 (h0rem hW0)
    -- each term is a convex combination inside its term set
    have hmix : ∀ k ≤ η, θ ^ (k + 1) • y k
        + (θ - θ ^ (k + 1)) • ((ρ / (Nat.factorial (k + 1) : ℝ)) • (N k *ᵥ -v)) ∈ (T k).toSet := by
      intro k hk
      have hpow : θ ^ (k + 1) ≤ θ := by
        rw [pow_succ]
        exact mul_le_of_le_one_left hθ0 (pow_le_one₀ hθ0 hθ1)
      have h := (Zonotope.convex_toSet (T k)).sum_mem (t := Finset.univ)
        (w := ![θ ^ (k + 1), θ - θ ^ (k + 1), 1 - θ])
        (z := ![y k, (ρ / (Nat.factorial (k + 1) : ℝ)) • (N k *ᵥ -v), 0])
        (fun i _ => by
          fin_cases i
          · exact pow_nonneg hθ0 _
          · exact sub_nonneg.mpr hpow
          · exact sub_nonneg.mpr hθ1)
        -- the dropped branch: a convex combination per order
        (by simp [Fin.sum_univ_three])
        (fun i _ => by
          fin_cases i
          · exact hy k hk
          · exact (hT k hk _ (hN k hk)).1 _ hneg
          · exact hT0mem k hk)
      simpa [Fin.sum_univ_three] using h
    set z := x t + (1 - θ) • τ with hz
    -- the witnesses: `τ` itself twice, no curvature
    refine ⟨τ, hτm, 0, ?_, τ, hτm, z, ?_, ?_⟩
    · show (0 : Vec ℝ n) ∈ (Zonotope.origin n : Zonotope (Vec 𝕋 n)).toSet
      rw [Zonotope.origin_exact]
      rfl
    -- the point of the input set that the run and the cancelled constant part make
    · have hzeq : z = ∑ k ∈ Finset.range (η + 1), (θ ^ (k + 1) • y k
          + (θ - θ ^ (k + 1)) • ((ρ / (Nat.factorial (k + 1) : ℝ)) • (N k *ᵥ -v)))
          + Nw *ᵥ (ρ • b) + (∑ k ∈ Finset.range (η + 1), cv k + Nv *ᵥ (ρ • v)) := by
        have hsum : ∑ k ∈ Finset.range (η + 1), (θ ^ (k + 1) • y k
              + (θ - θ ^ (k + 1)) • ((ρ / (Nat.factorial (k + 1) : ℝ)) • (N k *ᵥ -v)))
            = ∑ k ∈ Finset.range (η + 1), θ ^ (k + 1) • y k
              + ∑ k ∈ Finset.range (η + 1), θ ^ (k + 1) • cv k
              - θ • ∑ k ∈ Finset.range (η + 1), cv k := by
          rw [Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [hcv, Matrix.mulVec_neg, smul_neg, sub_smul]
          abel
        rw [hz, hτ, Matrix.zero_mulVec, add_zero, hxt, hsum, sub_smul, one_smul]
        abel
      rw [hzeq]
      exact hinputmem _ (hfold _ (fun k => (ρ / (Nat.factorial (k + 1) : ℝ)) • N k) hmix
        (fun k hk => (hT k hk _ (hN k hk)).2)).1 Nw hNw _ (htau N hN Nv hNv)
    · rw [add_zero, hz, sub_smul, one_smul]
      abel
  · -- 11. the curvature of the constant input
    have hres' := (Option.some.inj hres).symm
    subst hres'
    refine ⟨fun t ht => ?_, hend _ rfl⟩
    obtain ⟨y, N, Nw, Nv, hy, hN, hNw, hNv, hW0, hNve, hxt⟩ := hsplit t ht
    set θ := t / ρ with hθdef
    obtain ⟨hθ0, hθ1⟩ := hθ t ht
    set cv : ℕ → Vec ℝ n := fun k => (ρ / (Nat.factorial (k + 1) : ℝ)) • (N k *ᵥ v) with hcv
    set τ := ∑ k ∈ Finset.range (η + 1), cv k + (0 : Mat ℝ n n) *ᵥ (ρ • v) with hτ
    have hτm : τ ∈ trans.toSet := htau N hN 0 (h0rem hW0)
    set κ := ∑ k ∈ Finset.range (η + 1), (θ ^ (k + 1) - θ) • cv k + Nv *ᵥ (ρ • v) with hκ
    set z := (∑ k ∈ Finset.range (η + 1), θ ^ (k + 1) • y k + Nw *ᵥ (ρ • b)) + τ with hz
    have hym : ∀ k ≤ η, θ ^ (k + 1) • y k ∈ (T k).toSet := fun k hk =>
      (Zonotope.convex_toSet (T k)).smul_mem_of_zero_mem (hT0mem k hk) (hy k hk)
        ⟨pow_nonneg hθ0 _, pow_le_one₀ hθ0 hθ1⟩
    refine ⟨τ, hτm, κ, ?_, τ, hτm, z, ?_, ?_⟩
    rotate_left
    · exact hinputmem _ (hfold _ (fun k => (ρ / (Nat.factorial (k + 1) : ℝ)) • N k) hym
        (fun k hk => (hT k hk _ (hN k hk)).2)).1 Nw hNw _ hτm
    -- the chord and the curvature add up to the constant part of the run
    · have hsum : ∑ k ∈ Finset.range (η + 1), (θ ^ (k + 1) - θ) • cv k
          = ∑ k ∈ Finset.range (η + 1), θ ^ (k + 1) • cv k
            - θ • ∑ k ∈ Finset.range (η + 1), cv k := by
        rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => sub_smul _ _ _
      rw [hz, hκ, hτ, Matrix.zero_mulVec, add_zero, hxt, hsum]
      abel
    · rw [Bool.not_eq_true, Bool.not_eq_false', Bool.and_eq_true, Bool.and_eq_true,
        Bool.and_eq_true] at hcond
      obtain ⟨⟨⟨hn2, hε⟩, hd⟩, hnz⟩ := hcond
      -- the orders `1 … η-1` as a matrix of the tie
      set m : ℕ → Mat ℝ n n := fun j => ((Nat.factorial (j + 2) : ℝ))⁻¹ •
        ((if j + 2 ≤ η then (θ ^ (j + 2) - θ) * ρ else 0) • N (j + 1)) with hm
      set term : ℕ → Interval (Mat 𝕋 n n) := fun i =>
        (Interval.smul (MatExp.invFactorialBounds i).inf (MatExp.invFactorialBounds i).sup
          (Interval.smul (mulDown (MatExp.corrCoeffLowTight i) r) zero
            (LinParamSys.seriesPower zonoPowers intPowers (i - 1)))).materialiseMat with hterm'
      have hpow : ∀ k, 1 ≤ k → k ≤ η →
          N k ∈ (LinParamSys.seriesPower zonoPowers intPowers k).toSet := fun k hk1 hk =>
        LinParamSys.mem_seriesPower hPowZ hPowI hk1 hk (hN k hk).1
      -- each order lies in the box of the tie
      have hmterm : ∀ j, j + 1 ≤ η → m j ∈ (term (j + 2)).toSet := by
        intro j hj
        have hlow : toReal (mulDown (MatExp.corrCoeffLowTight (j + 2)) r)
            ≤ CORALean.Real.MatExp.corrCoeff (j + 2) * ρ :=
          (mulDown_le_mul _ _).trans (mul_le_mul_of_nonneg_right
            (MatExp.corrCoeffLowTight_le (by omega)) hr.le)
        have hco : ∀ s : ℝ, 0 ≤ s →
            CORALean.Real.MatExp.corrCoeff (j + 2) ≤ s ^ (j + 2) - s :=
          fun s hs => CORALean.Real.MatExp.corrCoeff_le_sub (by omega) hs
        have hc : toReal (mulDown (MatExp.corrCoeffLowTight (j + 2)) r)
              ≤ (if j + 2 ≤ η then (θ ^ (j + 2) - θ) * ρ else 0)
            ∧ (if j + 2 ≤ η then (θ ^ (j + 2) - θ) * ρ else 0) ≤ toReal (zero : 𝕋) := by
          rw [toReal_zero]
          split_ifs
          · refine ⟨hlow.trans (mul_le_mul_of_nonneg_right (hco θ hθ0) hr.le), ?_⟩
            refine mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ?_) hr.le
            -- each entry of the tie, at its scalar
            rw [pow_succ]
            exact mul_le_of_le_one_left hθ0 (pow_le_one₀ hθ0 hθ1)
          · have h0 := hco 0 le_rfl
            rw [zero_pow (by omega), sub_zero] at h0
            exact ⟨hlow.trans (mul_nonpos_of_nonpos_of_nonneg h0 hr.le), le_rfl⟩
        have hw := MatExp.invFactorialBounds_mem (𝕋 := 𝕋) (j + 2)
        have hNj := hpow (j + 1) (by omega) hj
        simp only [hterm', hm]
        rw [Interval.materialiseMat_eq]
        refine Interval.smul_outer hw.1 hw.2 _ (Interval.smul_outer hc.1 hc.2 _ ?_)
        rwa [show j + 2 - 1 = j + 1 by omega]
      -- the fold of the tie holds the sum of the orders
      have hη1 : η - 2 + 1 ≤ η := by omega
      have hmtie : ∀ j, j + 1 ≤ η → ∑ i ∈ Finset.range (j + 1), m i
          ∈ ((List.range j).foldl (fun sum k => (Interval.matPlus sum (term
              (k + 3))).materialiseMat)
            (term 2)).toSet := by
        intro j
        induction j with
        | zero => intro h; rw [Finset.sum_range_one]; exact hmterm 0 h
        | succ j ih =>
          intro h
          rw [Finset.sum_range_succ, List.range_succ, List.foldl_append]
          simp only [List.foldl_cons, List.foldl_nil]
          rw [Interval.materialiseMat_eq]
          exact Interval.matPlus_outer _ _ (ih (by omega)) (hmterm (j + 1) h)
      set Mt := ∑ i ∈ Finset.range (η - 2 + 1), m i with hMt
      set f : ℕ → Vec ℝ n := fun k => (θ ^ (k + 1) - θ) • cv k with hf
      -- the orders up to `η - 1` of the curvature are the tie applied to `v`
      have hmf : ∀ i, i + 2 ≤ η → m i *ᵥ v = f (i + 1) := by
        intro i hi
        simp only [hm, hf, hcv, if_pos hi, Matrix.smul_mulVec, smul_smul]
        congr 1
        rw [show i + 1 + 1 = i + 2 from rfl]
        ring
      have hMtv : Mt *ᵥ v = ∑ i ∈ Finset.range (η - 1), f (i + 1) := by
        rw [hMt, Matrix.sum_mulVec]
        rcases Nat.lt_or_ge η 2 with h2 | h2
        · have h1 : η = 1 := by omega
          rw [h1]
          simp only [Nat.sub_self, Nat.reduceSub, zero_add, Finset.sum_range_one,
            Finset.range_zero, Finset.sum_empty, hm]
          rw [if_neg (by omega), zero_smul, smul_zero, Matrix.zero_mulVec]
        · rw [show η - 2 + 1 = η - 1 by omega]
          exact Finset.sum_congr rfl fun i hi => hmf i (by
            have := Finset.mem_range.mp hi; omega)
      -- the orders split into those of the tie, the first and the last
      have hsumf : ∑ k ∈ Finset.range (η + 1), f k = Mt *ᵥ v + f η := by
        rw [Finset.sum_range_succ, hMtv]
        congr 1
        conv_lhs => rw [show η = η - 1 + 1 by omega]
        rw [Finset.sum_range_succ']
        have h0 : f 0 = 0 := by simp only [hf, zero_add, pow_one, sub_self, zero_smul]
        rw [h0, add_zero]
      -- the rest of the constant part, at most Liou's remainder
      set g : ℕ → ℝ := fun j => ρ ^ (j + η + 1) * a ^ (j + η) / (Nat.factorial (j + η + 1) : ℝ)
        with hg
      have hg0 : ∀ j, 0 ≤ g j := fun j => div_nonneg
        (mul_nonneg (pow_nonneg hr.le _) (pow_nonneg ha0 _)) (by positivity)
      have hgform : ∀ j, g j = ρ * ((ρ * a) ^ (j + η) / (Nat.factorial (j + η + 1) : ℝ)) :=
        fun j => by rw [hg, mul_pow]; dsimp only; rw [pow_succ]; ring
      have hgs : Summable g := by
        refine Summable.of_nonneg_of_le hg0 (fun j => ?_)
          (((summable_nat_add_iff (f := fun i : ℕ => (ρ * a) ^ i / (Nat.factorial i : ℝ)) η).mpr
            (Real.summable_pow_div_factorial (ρ * a))).mul_left ρ)
        rw [hgform]
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
          (pow_nonneg (mul_nonneg hr.le ha0) _) (by positivity)
          (Nat.cast_le.mpr (Nat.factorial_le (by omega)))) hr.le
      -- every term of the constant input is within the norm bound of its order
      have hterm_v : ∀ j, 1 ≤ j → ‖CORALean.Real.MatExp.peanoBakerInputTerm A (fun _ => v) j t‖
          ≤ ρ ^ (j + 1) * a ^ j / (Nat.factorial (j + 1) : ℝ) * ‖v‖ := by
        intro j hj
        have hpb := CORALean.Real.MatExp.peanoBaker_mem_products hA hnorm hr
          (P := Metric.closedBall 0 ((ρ * a) ^ j)) (convex_closedBall _ _)
          Metric.isClosed_closedBall j fun s hs => mem_closedBall_zero_iff.mpr
            (hs ▸ hprod s (by rintro rfl; simp only [List.length_nil] at hs; omega))
        obtain ⟨y', hy', he⟩ := hpb.2 hvi (U := {v}) ht.1 fun s _ => rfl
        have hball : y' ∈ Metric.closedBall (0 : Vec ℝ n) ((ρ * a) ^ j * ‖v‖) := by
          refine closure_minimal (convexHull_min ?_ (convex_closedBall _ _))
            Metric.isClosed_closedBall hy'
          rintro _ ⟨M', hM', p, rfl, rfl⟩
          rw [mem_closedBall_zero_iff] at hM' ⊢
          exact (Matrix.linfty_opNorm_mulVec _ _).trans
            (mul_le_mul_of_nonneg_right hM' (norm_nonneg _))
        rw [mem_closedBall_zero_iff] at hball
        -- the ball of radius `(r a)^j` holds its product
        have hc : 0 ≤ t ^ (j + 1) / (Nat.factorial (j + 1) * ρ ^ j) :=
          div_nonneg (pow_nonneg ht.1 _) (mul_nonneg (by positivity) (pow_nonneg hr.le _))
        rw [← he]
        show ‖(t ^ (j + 1) / (Nat.factorial (j + 1) * ρ ^ j)) • y'‖ ≤ _
        rw [norm_smul, Real.norm_of_nonneg hc]
        refine (mul_le_mul_of_nonneg_left hball hc).trans ?_
        have h1 : t ^ (j + 1) / (Nat.factorial (j + 1) * ρ ^ j)
            ≤ ρ ^ (j + 1) / (Nat.factorial (j + 1) * ρ ^ j) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ ht.1 ht.2 _)
            (mul_nonneg (by positivity) (pow_nonneg hr.le _))
        refine (mul_le_mul_of_nonneg_right h1
          (mul_nonneg (pow_nonneg (mul_nonneg hr.le ha0) _) (norm_nonneg _))).trans_eq ?_
        have := hr.ne'
        rw [mul_pow]
        field_simp
      -- the order `η`, whose set of the power is inside the ball too
      have hfη : ‖f η‖ ≤ g 0 * ‖v‖ := by
        have habs : |θ ^ (η + 1) - θ| ≤ 1 := by
          have h1 : θ ^ (η + 1) ≤ 1 := pow_le_one₀ hθ0 hθ1
          have h2 : 0 ≤ θ ^ (η + 1) := pow_nonneg hθ0 _
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hNη : ‖N η‖ ≤ (ρ * a) ^ η := by
          have h := mem_closedBall_zero_iff.mp (hN η le_rfl).2
          rwa [hrad, show (fun k => if k = 0 then ‖(1 : Mat ℝ n n)‖ else (ρ * a) ^ k) η
            = (ρ * a) ^ η from if_neg (by omega)] at h
        have hc : 0 ≤ ρ / (Nat.factorial (η + 1) : ℝ) := div_nonneg hr.le (by positivity)
        show ‖(θ ^ (η + 1) - θ) • (ρ / (Nat.factorial (η + 1) : ℝ)) • (N η *ᵥ v)‖ ≤ _
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hc]
        refine (mul_le_of_le_one_left (mul_nonneg hc (norm_nonneg _)) habs).trans ?_
        refine (mul_le_mul_of_nonneg_left ((Matrix.linfty_opNorm_mulVec _ _).trans
          (mul_le_mul_of_nonneg_right hNη (norm_nonneg _))) hc).trans_eq ?_
        rw [hgform, zero_add]
        ring
      -- the orders past `η`, as a series
      have htailv : ‖Nv *ᵥ (ρ • v)‖ ≤ (∑' j, g (j + 1)) * ‖v‖ := by
        rw [hNve]
        have hg1 : Summable fun j => g (j + 1) := (summable_nat_add_iff 1).mpr hgs
        refine tsum_of_norm_bounded (hg1.hasSum.mul_right ‖v‖) fun j => ?_
        have h := hterm_v (j + (η + 1)) (by omega)
        rwa [show j + (η + 1) + 1 = j + 1 + η + 1 by omega,
          show ρ ^ (j + 1 + η + 1) * a ^ (j + (η + 1)) = ρ ^ (j + 1 + η + 1) * a ^ (j + 1 + η) by
            rw [show j + (η + 1) = j + 1 + η by omega]] at h
      -- Liou's `phi/a` bounds the series, and `0` at `a = 0`
      have hliou : ∑' j, g j ≤ toReal vb := by
        rcases Bool.eq_false_or_eq_true (le normA FloatOps.zero) with hz | hz
        · have ha00 : a = 0 := by
            have h := toReal_le_of_le hz
            rw [toReal_zero] at h
            exact le_antisymm h ha0
          have hg00 : g = fun _ => 0 := funext fun j => by
            rw [hg]; dsimp only; rw [ha00, zero_pow (by omega), mul_zero, zero_div]
          rw [hvb, if_pos hz, hg00, tsum_zero, toReal_zero]
        · have hlt : ltStrict FloatOps.zero normA = true := by
            rw [Bool.or_eq_true] at hnz
            exact hnz.resolve_left (by rw [hz]; exact Bool.false_ne_true)
          have hapos : 0 < a := by
            have h := toReal_lt_of_ltStrict hlt
            rwa [toReal_zero] at h
          have hn2' : 0 < toReal (nsmulDown (η + 2) (FloatOps.one : 𝕋)) := by
            have h := toReal_lt_of_ltStrict hn2
            rwa [toReal_zero] at h
          have hn2le : toReal (nsmulDown (η + 2) (FloatOps.one : 𝕋)) ≤ (η : ℝ) + 2 := by
            -- `a > 0`: every guard is a strict sign of a rounded value
            refine (nsmulDown_le _ _).trans_eq ?_
            rw [toReal_one, mul_one]; push_cast; ring
          set εf := divUp (mulUp normA r) (nsmulDown (η + 2) FloatOps.one) with hεf
          have hρa : 0 ≤ ρ * a := mul_nonneg hr.le ha0
          have hεle : ρ * a / ((η : ℝ) + 2) ≤ toReal εf := by
            refine le_trans ?_ (div_le_divUp _ _ hn2')
            have h1 : ρ * a ≤ toReal (mulUp normA r) := by
              rw [mul_comm]; exact mul_le_mulUp _ _
            exact (div_le_div_of_nonneg_left hρa hn2' hn2le).trans
              (div_le_div_of_nonneg_right h1 hn2'.le)
          have hε1 : toReal εf < 1 := by
            have h := toReal_lt_of_ltStrict hε
            rwa [toReal_one] at h
          have hεr : ρ * a / ((η : ℝ) + 2) < 1 := hεle.trans_lt hε1
          have hd0 : 0 < toReal (mulDown (MatExp.factorialDown (η + 1))
              (subDown FloatOps.one εf)) := by
            have h := toReal_lt_of_ltStrict hd
            rwa [toReal_zero] at h
          have hfd := MatExp.factorialDown_mem (𝕋 := 𝕋) (η + 1)
          -- the denominator and the numerator against their real values
          have hF : 0 < toReal (MatExp.factorialDown (𝕋 := 𝕋) (η + 1)) := one_pos.trans_le hfd.1
          have hdle : toReal (mulDown (MatExp.factorialDown (η + 1)) (subDown FloatOps.one εf))
              ≤ (Nat.factorial (η + 1) : ℝ) * (1 - ρ * a / ((η : ℝ) + 2)) := by
            have hS : toReal (subDown FloatOps.one εf) ≤ 1 - toReal εf := by
              have h := subDown_le_sub (FloatOps.one : 𝕋) εf
              rwa [toReal_one] at h
            refine (mulDown_le_mul _ _).trans ?_
            exact mul_le_mul hfd.2 (hS.trans (sub_le_sub_left hεle 1))
              (pos_of_mul_pos_right (hd0.trans_le (mulDown_le_mul _ _)) hF.le).le (by positivity)
          have hnum : (ρ * a) ^ (η + 1)
              ≤ toReal (mulUp (MatExp.powUp (η + 1) normA) (MatExp.powUp (η + 1) r)) := by
            rw [mul_pow, mul_comm]
            refine le_trans ?_ (mul_le_mulUp _ _)
            exact mul_le_mul (MatExp.le_powUp ha0 _) (MatExp.le_powUp hr.le _)
              (pow_nonneg hr.le _) ((pow_nonneg ha0 _).trans (MatExp.le_powUp ha0 _))
          -- the closed form of the tail
          have htl := CORALean.Real.tsum_le_expTail (c := ρ * a) (s := a⁻¹) hρa
              (inv_nonneg.mpr ha0) η
            hεr
            (a := g) hg0 fun j => le_of_eq (by
              have := hapos.ne'
              rw [hg, show j + (η + 1) = j + η + 1 by omega, mul_pow]
              dsimp only
              rw [pow_succ a]
              field_simp)
          rw [hvb, if_neg (by rw [hz]; exact Bool.false_ne_true)]
          refine htl.trans (le_trans ?_ (div_le_divUp _ _ hapos))
          rw [inv_mul_eq_div]
          refine div_le_div_of_nonneg_right (le_trans ?_ (div_le_divUp _ _ hd0)) ha0
          have h1 : 0 < 1 - ρ * a / ((η : ℝ) + 2) := by linarith
          have hF' : (0 : ℝ) < Nat.factorial (η + 1) := by positivity
          rw [← div_eq_mul_inv, div_div]
          exact (div_le_div_of_nonneg_left (pow_nonneg hρa _) hd0 hdle).trans
            (div_le_div_of_nonneg_right hnum hd0.le)
      -- so a matrix within `v` carries the rest
      have hq : ‖f η + Nv *ᵥ (ρ • v)‖ ≤ ‖v‖ * toReal vb := by
        refine (norm_add_le _ _).trans ((add_le_add hfη htailv).trans ?_)
        rw [← add_mul, mul_comm, ← hgs.tsum_eq_zero_add]
        exact mul_le_mul_of_nonneg_left hliou (norm_nonneg _)
      have hvb0 : 0 ≤ toReal vb := (tsum_nonneg hg0).trans hliou
      obtain ⟨E, hE, hEv⟩ := CORALean.Real.exists_mulVec_eq_of_norm_le hvb0 hq
      have hEm : E ∈ (⟨fun _ _ => neg vb, fun _ _ => vb⟩ : Interval (Mat 𝕋 n n)).toSet :=
        Interval.mem_mat_iff.mpr fun i j => by
          have h := abs_le.mp (hE i j)
          show toReal (neg vb) ≤ E i j ∧ E i j ≤ toReal vb
          rw [toReal_neg]
          exact h
      have hκ' : κ = (Mt + E) *ᵥ v := by
        rw [Matrix.add_mulVec, hEv, hκ, ← add_assoc, ← hsumf]
      -- the curvature is in the matrix of the tie and of the remainder, applied to `v`
      rw [hκ']
      refine Mtimes.mtimes_outer (𝕄 := ℐ[𝕋]) (ContSet := 𝒵[𝕋]) _ vT
        (Set.mem_biUnion ?_ (Set.mem_image_of_mem _ hvvT))
      show Mt + E ∈ Interval.toSet _
      rw [Interval.materialiseMat_eq]
      exact Interval.matPlus_outer _ _ (hmtie (η - 2) hη1) hEm

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
