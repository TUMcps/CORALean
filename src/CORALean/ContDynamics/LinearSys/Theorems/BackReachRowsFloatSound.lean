module

public import CORALean.ContDynamics.LinearSys.Operations.BackReachRowsFloat
public import CORALean.ContDynamics.LinearSys.Theorems.BackReachSetForallExistsExactEq
public import CORALean.ContDynamics.LinearSys.Theorems.BackReachSupportSucc
public import CORALean.ContDynamics.LinearSys.Theorems.DotProductExpMulVecLeMaxAdd
public import CORALean.ContDynamics.LinearSys.Theorems.SampledDistanceFloatSound
public import CORALean.ContSet.Interval.Float.Theorems.Basic
public import CORALean.ContSet.Interval.Float.Theorems.MatMulOuter
public import CORALean.ContSet.Interval.Float.Theorems.MemPoint

@[expose] public section

/-!
# Every state that cannot avoid the target satisfies the float rows

Let some disturbance reach the target `C x ≤ d` at `N Δt` from `x` whatever the input does,
[1, Def. 6]. Then `x` satisfies the normals of `backReachRowsFloat` up to `spread · ‖x‖`, and
`e^{A N Δt} x` satisfies the normals of the target with the new offsets, exactly: the
set of [1, Prop. 3] from outside. After every step the normals are those of the exact set up to
their spread, and some input takes the offsets down as far as computed.

## Inputs
* `sys` – linear system
* `M` – computed exponential of a step
* `T` – computed integral of the exponential over a step
* `Δt` – step size
* `N` – number of steps
* `C` – normals of the target
* `d` – offsets of the target
* `B` – input matrix
* `cu` – center of the input set
* `Gu` – generators of the input set, as columns
* `E` – disturbance matrix
* `cw` – center of the disturbance set
* `Gw` – generators of the disturbance set, as columns

## Hypotheses
* `hΔt` – the step size is not negative

## Conclusion
* the rows hold at every state of the exact set

## References

* [1] [M. Wetzlinger and M. Althoff. "Backward Reachability Analysis of Perturbed Continuous-Time
      Linear Systems Using Set Propagation". IEEE Transactions on Automatic Control,
      2026.](../../../../../references/2026/wetzlinger-tac-backward-reachability.md)
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic Matrix NormedSpace Set

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m p r q k : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The points of `B (c + G [-1, 1])`. -/
private def aux_set (B : Mat 𝕋 n m) (c : Vec 𝕋 m) (G : Mat 𝕋 m p) : Set (Vec ℝ n) :=
  (fun β : Vec ℝ p => toRealMat B *ᵥ (toRealVec c + toRealMat G *ᵥ β)) '' Icc (-1) 1

/-- A vector as a matrix of one column. -/
private def aux_column (c : Vec 𝕋 m) : Mat 𝕋 m 1 := fun j _ => c j

/-- `v · x` is at most the 1-norm of `v` times a bound of `x`. -/
private theorem aux_dot_le {l : ℕ} (v x : Vec ℝ l) {b : ℝ} (hx : ∀ j, |x j| ≤ b) :
    |v ⬝ᵥ x| ≤ (∑ j, |v j|) * b := by
  rw [dotProduct, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _)

/-- The 1-norm of a row times a matrix with bounded rows. -/
private theorem aux_row_mul {l t : ℕ} (v : Vec ℝ l) (X : Mat ℝ l t) {b : ℝ}
    (hX : ∀ i, ∑ j, |X i j| ≤ b) : -- --- CONCL ---
    ∑ j, |(v ᵥ* X) j| ≤ (∑ i, |v i|) * b := by -- --- PROOF ---
  calc ∑ j, |(v ᵥ* X) j| ≤ ∑ j, ∑ i, |v i| * |X i j| := Finset.sum_le_sum fun j _ => by
        rw [Matrix.vecMul, dotProduct]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        simp only [abs_mul]
    _ = ∑ i, |v i| * ∑ j, |X i j| := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    _ ≤ (∑ i, |v i|) * b := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hX i) (abs_nonneg _)

/-- The computed row norm bounds the exact one. -/
private theorem aux_rowNorm (X : Mat 𝕋 k n) (i : Fin k) :
    ∑ j, |toRealMat X i j| ≤ toReal (LinearSys.step_rowNorm X i) := by
  rw [LinearSys.step_rowNorm, Interval.materialise_eq]
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) (sum_le_sumUp _)
  exact (toReal_absolute (X i j)).ge

/-- The largest computed row norm, at least 0, bounds every row. -/
private theorem aux_rowMax (X : Mat 𝕋 k n) (i : Fin k) :
    ∑ j, |toRealMat X i j|
      ≤ toReal (maximum FloatOps.zero (maximumOver (LinearSys.step_rowNorm X))) := by
  rw [toReal_maximum]
  exact (aux_rowNorm X i).trans ((le_maximumOver _ i).trans (le_max_right _ _))

/-- A maximum with zero is not negative. -/
private theorem aux_max_nonneg (a : 𝕋) : 0 ≤ toReal (maximum FloatOps.zero a) := by
  rw [toReal_maximum, toReal_zero]; exact le_max_left _ _

/-- The size of a set bounds every coordinate of its points. -/
private theorem aux_size (B : Mat 𝕋 n m) (c : Vec 𝕋 m) (G : Mat 𝕋 m p) {x : Vec ℝ n}
    (hx : x ∈ aux_set B c G) (i : Fin n) : -- --- CONCL ---
    |x i| ≤ toReal (LinearSys.step_setSize B c G) := by -- --- PROOF ---
  obtain ⟨β, hβ, rfl⟩ := hx
  have h1 : ∀ j, |(toRealVec c + toRealMat G *ᵥ β) j| ≤ toReal (maximum FloatOps.zero
      (maximumOver fun j => addUp (absolute (c j)) (sumUp fun g => absolute (G j g)))) := by
    intro j
    rw [toReal_maximum]
    refine le_trans ?_ ((le_maximumOver _ j).trans (le_max_right _ _))
    refine le_trans ((abs_add_le _ _).trans (add_le_add (toReal_absolute (c j)).ge ?_))
      (add_le_addUp _ _)
    have h2 := aux_dot_le (toRealMat G j) β (b := 1) fun g => abs_le.mpr ⟨hβ.1 g, hβ.2 g⟩
    rw [mul_one] at h2
    refine h2.trans (le_trans (Finset.sum_le_sum fun g _ => ?_) (sum_le_sumUp _))
    exact (toReal_absolute (G j g)).ge
  refine (aux_dot_le (toRealMat B i) _ h1).trans ?_
  exact (mul_le_mul_of_nonneg_right (aux_rowMax B i) (aux_max_nonneg _)).trans (mul_le_mulUp _ _)

/-- The entries of an interval product hold the product of the matrices in the factors. -/
private theorem aux_mul_mem {l t : ℕ} {I : Interval (Mat 𝕋 k l)} {J : Interval (Mat 𝕋 l t)}
    {X : Mat ℝ k l} {Z : Mat ℝ l t} (hX : X ∈ I.toSet) (hZ : Z ∈ J.toSet) (i : Fin k) (j : Fin t) :
    toReal ((Interval.matMul I J).inf i j) ≤ (X * Z) i j
      ∧ (X * Z) i j ≤ toReal ((Interval.matMul I J).sup i j) :=
  Interval.mem_mat_iff.mp (Interval.matMul_outer I J hX hZ) i j

/-- Some input takes at least `step_inputGain` off the row `v`, where `v` is within `ζ` of a row of
the box `V`. -/
private theorem aux_gain {V : Interval (Mat 𝕋 k n)} {X : Mat ℝ k n} {B : Mat 𝕋 n m} {c : Vec 𝕋 m}
    {G : Mat 𝕋 m p} (hX : X ∈ V.toSet) {ζ : Vec 𝕋 k} (i : Fin k) {v : Vec ℝ n}
    (hv : ∑ j, |v j - X i j| ≤ toReal (ζ i)) : -- --- CONCL ---
    ∃ u ∈ aux_set B c G, toReal (LinearSys.step_inputGain
      (Interval.matMul V (Interval.point B)) ζ c G (LinearSys.step_setSize B c G) i)
        ≤ v ⬝ᵥ u := by -- --- PROOF ---
  have hXB := Interval.matMul_outer V _ hX (Interval.mem_point B)
  set VB := Interval.matMul V (Interval.point B)
  -- the signs of the row on the generators
  set g : Vec ℝ p := (X * toRealMat B * toRealMat G) i with hg
  set β : Vec ℝ p := fun j => if 0 ≤ g j then 1 else -1 with hβ
  have hβ1 : β ∈ Icc (-1 : Vec ℝ p) 1 := by
    constructor <;> intro j <;> simp only [hβ, Pi.neg_apply, Pi.one_apply] <;> split_ifs <;>
      norm_num
  have hgβ : ∀ j, g j * β j = |g j| := fun j => by
    simp only [hβ]
    split_ifs with h
    · rw [mul_one, abs_of_nonneg h]
    · rw [mul_neg_one, abs_of_neg (not_le.mp h)]
  set u : Vec ℝ n := toRealMat B *ᵥ (toRealVec c + toRealMat G *ᵥ β) with hu
  have hmem : u ∈ aux_set B c G := ⟨β, hβ1, rfl⟩
  refine ⟨u, hmem, ?_⟩
  -- the row `X i` on `u`: the center and the magnitudes
  have h1 : X i ⬝ᵥ u = (X * toRealMat B * toRealMat (aux_column c)) i 0 + ∑ j, |g j| := by
    have h2 : X i ⬝ᵥ u = ((X * toRealMat B) *ᵥ (toRealVec c + toRealMat G *ᵥ β)) i := by
      rw [hu, ← Matrix.mulVec_mulVec]; rfl
    rw [h2, Matrix.mulVec_add, Matrix.mulVec_mulVec, Pi.add_apply]
    congr 1
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ => hgβ j
  have hc := (aux_mul_mem hXB (Interval.mem_point (aux_column c)) i 0).1
  have hG := fun j => aux_mul_mem hXB (Interval.mem_point G) i j
  have hsum : toReal (sumDown fun j => maximum FloatOps.zero (maximum
      ((Interval.matMul VB (Interval.point G)).inf i j)
      (FloatOps.neg ((Interval.matMul VB (Interval.point G)).sup i j)))) ≤ ∑ j, |g j| := by
    refine (sumDown_le_sum _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [toReal_maximum, toReal_maximum, toReal_zero, toReal_neg]
    refine max_le (abs_nonneg _) (max_le ((hG j).1.trans (le_abs_self _)) ?_)
    exact (neg_le_neg (hG j).2).trans (neg_le_abs _)
  -- the error of the row
  have h3 := aux_dot_le (fun j => v j - X i j) u (aux_size B c G hmem)
  have h4 : (fun j => v j - X i j) ⬝ᵥ u = v ⬝ᵥ u - X i ⬝ᵥ u := by
    rw [← sub_dotProduct]; rfl
  rw [h4] at h3
  have hs0 : 0 ≤ toReal (LinearSys.step_setSize B c G) :=
    (mul_nonneg (aux_max_nonneg _) (aux_max_nonneg _)).trans (mul_le_mulUp _ _)
  have h5 := (mul_le_mul_of_nonneg_right hv hs0).trans (mul_le_mulUp _ _)
  have h6 := neg_abs_le (v ⬝ᵥ u - X i ⬝ᵥ u)
  rw [LinearSys.step_inputGain, Interval.materialiseMat_eq]
  refine (subDown_le_sub _ _).trans ?_
  -- the two parts together
  have h7 := addDown_le_add ((Interval.matMul VB (Interval.point fun j (_ : Fin 1) => c j)).inf i 0)
    (sumDown fun j => maximum FloatOps.zero (maximum
      ((Interval.matMul VB (Interval.point G)).inf i j)
      (FloatOps.neg ((Interval.matMul VB (Interval.point G)).sup i j))))
  change toReal ((Interval.matMul VB (Interval.point fun j (_ : Fin 1) => c j)).inf i 0)
      ≤ (X * toRealMat B * toRealMat (aux_column c)) i 0 at hc
  linarith

/-- The row `-v` on the disturbances is at most `step_disturbanceSupport`, where `v` is within `η`
of the row of `L`. -/
private theorem aux_support {L : Mat 𝕋 k n} {η : Vec 𝕋 k} {E : Mat 𝕋 n r} {c : Vec 𝕋 r}
    {G : Mat 𝕋 r q} (i : Fin k) {v : Vec ℝ n}
    (hv : ∑ j, |v j - toRealMat L i j| ≤ toReal (η i)) {w : Vec ℝ n}
    (hw : w ∈ aux_set E c G) : -- --- CONCL ---
    -v ⬝ᵥ w ≤ toReal (LinearSys.step_disturbanceSupport L η E c G
      (LinearSys.step_setSize E c G) i) := by -- --- PROOF ---
  have hsize := aux_size E c G hw
  obtain ⟨β, hβ, hwdef⟩ := hw
  replace hwdef : w = toRealMat E *ᵥ (toRealVec c + toRealMat G *ᵥ β) := hwdef.symm
  set V := Interval.matMul (Interval.point L) (Interval.point E) with hV
  have hLE : toRealMat L * toRealMat E ∈ V.toSet :=
    Interval.matMul_outer _ _ (Interval.mem_point L) (Interval.mem_point E)
  -- the row of `L` on the point
  have h1 : toRealMat L i ⬝ᵥ w = (toRealMat L * toRealMat E * toRealMat (aux_column c)) i 0
      + (toRealMat L * toRealMat E * toRealMat G) i ⬝ᵥ β := by
    have h2 : toRealMat L i ⬝ᵥ w
        = ((toRealMat L * toRealMat E) *ᵥ (toRealVec c + toRealMat G *ᵥ β)) i := by
      rw [hwdef, ← Matrix.mulVec_mulVec]; rfl
    rw [h2, Matrix.mulVec_add, Matrix.mulVec_mulVec, Pi.add_apply]
    rfl
  have hc := (aux_mul_mem hLE (Interval.mem_point (aux_column c)) i 0).1
  change toReal ((Interval.matMul V (Interval.point fun j (_ : Fin 1) => c j)).inf i 0)
    ≤ (toRealMat L * toRealMat E * toRealMat (aux_column c)) i 0 at hc
  have hG := fun j => aux_mul_mem hLE (Interval.mem_point G) i j
  -- the generators
  have h3 : -((toRealMat L * toRealMat E * toRealMat G) i ⬝ᵥ β) ≤ toReal (sumUp fun j =>
      maximum (absolute ((Interval.matMul V (Interval.point G)).inf i j))
        (absolute ((Interval.matMul V (Interval.point G)).sup i j))) := by
    have h4 := aux_dot_le ((toRealMat L * toRealMat E * toRealMat G) i) β (b := 1)
      fun g => abs_le.mpr ⟨hβ.1 g, hβ.2 g⟩
    rw [mul_one] at h4
    refine (neg_le_abs _).trans (h4.trans (le_trans (Finset.sum_le_sum fun j _ => ?_)
      (sum_le_sumUp _)))
    rw [toReal_maximum, toReal_absolute, toReal_absolute]
    exact abs_le_max_abs_abs (hG j).1 (hG j).2
  -- the error of the row
  have h5 := aux_dot_le (fun j => v j - toRealMat L i j) w hsize
  have h6 : (fun j => v j - toRealMat L i j) ⬝ᵥ w = v ⬝ᵥ w - toRealMat L i ⬝ᵥ w := by
    rw [← sub_dotProduct]; rfl
  rw [h6] at h5
  have hs0 : 0 ≤ toReal (LinearSys.step_setSize E c G) :=
    (mul_nonneg (aux_max_nonneg _) (aux_max_nonneg _)).trans (mul_le_mulUp _ _)
  have h7 := (mul_le_mul_of_nonneg_right hv hs0).trans (mul_le_mulUp _ _)
  have h8 := neg_abs_le (v ⬝ᵥ w - toRealMat L i ⬝ᵥ w)
  rw [LinearSys.step_disturbanceSupport, Interval.materialiseMat_eq, Interval.materialiseMat_eq,
    neg_dotProduct, ← hV]
  refine le_trans ?_ (add_le_addUp _ _)
  have h9 := add_le_addUp (FloatOps.neg ((Interval.matMul V
    (Interval.point fun j (_ : Fin 1) => c j)).inf i 0)) (sumUp fun j =>
      maximum (absolute ((Interval.matMul V (Interval.point G)).inf i j))
        (absolute ((Interval.matMul V (Interval.point G)).sup i j)))
  rw [toReal_neg] at h9
  linarith

/-- The bend bounds `h²/8 ‖A‖² e^{h‖A‖}`. -/
private theorem aux_bend {A : Mat 𝕋 n n} {Δt γ : 𝕋} (hΔt : 0 ≤ toReal Δt)
    (hγ : LinearSys.step_bend A Δt = some γ) : -- --- CONCL ---
    toReal Δt ^ 2 / 8 * (‖toRealMat A‖ ^ 2 * Real.exp (toReal Δt * ‖toRealMat A‖))
      ≤ toReal γ := by -- --- PROOF ---
  simp only [LinearSys.step_bend, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Option.guard_eq_some'] at hγ
  obtain ⟨-, hy, rfl⟩ := hγ
  set a := maximum FloatOps.zero (maximumOver (LinearSys.step_rowNorm A)) with ha
  set x := mulUp Δt a with hx
  have hit : ∀ (j : ℕ) (v : 𝕋), toReal (half^[j] v) = toReal v / 2 ^ j := by
    intro j
    induction j with
    | zero => intro v; simp
    | succ j ih => intro v; rw [Function.iterate_succ_apply, ih, toReal_half, pow_succ]; ring
  -- the norm is the largest row sum
  have hA : ‖toRealMat A‖ ≤ toReal a := by
    rw [Matrix.linfty_opNorm_def]
    refine NNReal.coe_le_coe.mpr (Finset.sup_le (a := ⟨toReal a, aux_max_nonneg _⟩) fun i _ => ?_)
    rw [← NNReal.coe_le_coe]
    push_cast
    exact aux_rowMax A i
  have hxA : toReal Δt * ‖toRealMat A‖ ≤ toReal x :=
    (mul_le_mul_of_nonneg_left hA hΔt).trans (mul_le_mulUp _ _)
  have hx0 : 0 ≤ toReal x := (mul_nonneg hΔt (norm_nonneg _)).trans hxA
  -- `e^x` by the power of `1 / (1 - x/256)`
  set y := subDown FloatOps.one (half^[8] x) with hydef
  have hy0 : 0 < toReal y := by simpa [toReal_zero] using toReal_lt_of_ltStrict hy
  have hy1 : toReal y ≤ 1 - toReal x / 256 := by
    have h := subDown_le_sub FloatOps.one (half^[8] x)
    rw [hit, toReal_one] at h
    norm_num at h
    exact h
  have hexp : Real.exp (toReal x / 256) ≤ toReal (divUp FloatOps.one y) := by
    have h1 : toReal y ≤ Real.exp (-(toReal x / 256)) := by
      have := Real.add_one_le_exp (-(toReal x / 256))
      linarith
    have h2 : 1 / toReal y ≤ toReal (divUp FloatOps.one y) := by
      have := div_le_divUp FloatOps.one y hy0
      rwa [toReal_one] at this
    refine le_trans ?_ h2
    rw [le_div_iff₀ hy0]
    calc Real.exp (toReal x / 256) * toReal y
        ≤ Real.exp (toReal x / 256) * Real.exp (-(toReal x / 256)) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  -- the repeated squares
  have hsq : ∀ (j : ℕ) (v : 𝕋) (b : ℝ), 0 ≤ b → b ≤ toReal v →
      b ^ 2 ^ j ≤ toReal ((fun v => mulUp v v)^[j] v) := by
    intro j
    induction j with
    | zero => intro v b _ h; simpa using h
    | succ j ih =>
      intro v b hb h
      rw [Function.iterate_succ_apply, pow_succ', pow_mul]
      refine ih _ _ (sq_nonneg b) ((mul_le_mulUp v v).trans' ?_)
      rw [pow_two]
      exact mul_le_mul h h hb (hb.trans h)
  have he := hsq 8 _ _ (Real.exp_pos _).le hexp
  have he' : Real.exp (toReal x) ≤ toReal ((fun v => mulUp v v)^[8] (divUp FloatOps.one y)) := by
    refine le_trans (le_of_eq ?_) he
    rw [← Real.exp_nat_mul]
    norm_num
    ring_nf
  -- together
  rw [hit]
  have h1 := mul_le_mulUp (mulUp x x) ((fun v => mulUp v v)^[8] (divUp FloatOps.one y))
  have h2 := mul_le_mulUp x x
  have h3 : (toReal Δt * ‖toRealMat A‖) ^ 2 ≤ toReal (mulUp x x) := by
    refine le_trans ?_ h2
    rw [pow_two]
    exact mul_le_mul hxA hxA (mul_nonneg hΔt (norm_nonneg _)) hx0
  have h4 : (toReal Δt * ‖toRealMat A‖) ^ 2 * Real.exp (toReal Δt * ‖toRealMat A‖)
      ≤ toReal (mulUp x x) * toReal ((fun v => mulUp v v)^[8] (divUp FloatOps.one y)) :=
    mul_le_mul h3 ((Real.exp_le_exp.mpr hxA).trans he') (Real.exp_pos _).le
      ((sq_nonneg _).trans h3)
  refine (le_of_eq ?_).trans (div_le_div_of_nonneg_right (h4.trans h1) (by positivity))
  ring

/-- What holds of the rows after `k` steps. -/
private def aux_holds (sys : LinearSys 𝕋 n) (U W : Set (Vec ℝ n)) (h : ℝ) (C : Mat 𝕋 k n)
    (d : Vec 𝕋 k) (l : ℕ) (s : LinearSys.BackReachRows 𝕋 k n) : Prop :=
  ∀ i, ∑ j, |(toRealMat C i ᵥ* exp (((l : ℝ) * h) • toRealMat sys.A)) j - toRealMat s.normal i j|
      ≤ toReal (s.spread i) ∧
    ∃ p ∈ sys.inputReach (S := ExactSet) U (l * h),
      ∀ q ∈ sys.inputReach (S := ExactSet) W (l * h),
        toReal (d i) - toRealMat C i ⬝ᵥ p - toRealMat C i ⬝ᵥ q ≤ toReal (s.offset i)

/-- One step keeps it. -/
private theorem aux_next {sys : LinearSys 𝕋 n} {M T : Mat 𝕋 n n} {δ γ Δt : 𝕋} {B : Mat 𝕋 n m}
    {cu : Vec 𝕋 m} {Gu : Mat 𝕋 m p} {E : Mat 𝕋 n r} {cw : Vec 𝕋 r} {Gw : Mat 𝕋 r q}
    {C : Mat 𝕋 k n} {d : Vec 𝕋 k} {l : ℕ} {s : LinearSys.BackReachRows 𝕋 k n}
    (hΔt : 0 ≤ toReal Δt) (hγ : LinearSys.step_bend sys.A Δt = some γ) (hδ0 : 0 ≤ toReal δ)
    (hM : ∀ i, ∑ j, |(exp (toReal Δt • toRealMat sys.A) - toRealMat M) i j| ≤ toReal δ)
    (hT : ∀ i, ∑ j, |(CORALean.Real.MatExp.expIntegral (toRealMat sys.A) (toReal Δt)
      - toRealMat T) i j| ≤ toReal δ)
    (hU : Bornology.IsBounded (aux_set B cu Gu)) (hW : Bornology.IsBounded (aux_set E cw Gw))
    (hs : aux_holds sys (aux_set B cu Gu) (aux_set E cw Gw) (toReal Δt) C d l s) : -- --- CONCL ---
    aux_holds sys (aux_set B cu Gu) (aux_set E cw Gw) (toReal Δt) C d (l + 1)
      (LinearSys.step_backReachNext M T δ γ Δt B cu Gu E cw Gw s) := by -- --- PROOF ---
  intro i
  obtain ⟨hL, hp⟩ := hs i
  set Φ := exp (((l : ℝ) * toReal Δt) • toRealMat sys.A) with hΦ
  set v := toRealMat C i ᵥ* Φ with hv
  set F := exp (toReal Δt • toRealMat sys.A) with hF
  set I := CORALean.Real.MatExp.expIntegral (toRealMat sys.A) (toReal Δt) with hI
  have hℓ := aux_rowNorm s.normal i
  have hℓ0 : 0 ≤ toReal (LinearSys.step_rowNorm s.normal i) :=
    (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hℓ
  -- 1. the 1-norm of `v X - L X'` for a matrix `X` within `δ` of a float one `X'`
  have hgrow : ∀ (X : Mat ℝ n n) (X' : Mat 𝕋 n n),
      (∀ i, ∑ j, |(X - toRealMat X') i j| ≤ toReal δ) →
      ∑ j, |(v ᵥ* X) j - (toRealMat s.normal * toRealMat X') i j|
        ≤ toReal (mulUp (LinearSys.step_rowNorm s.normal i) δ) + toReal (mulUp (s.spread i)
          (addUp (maximum FloatOps.zero (maximumOver (LinearSys.step_rowNorm X'))) δ)) := by
    intro X X' hX
    have hXrow : ∀ i, ∑ j, |X i j| ≤ toReal
        (addUp (maximum FloatOps.zero (maximumOver (LinearSys.step_rowNorm X'))) δ) := by
      intro i
      refine le_trans ?_ (add_le_addUp _ _)
      refine le_trans ?_ (add_le_add (aux_rowMax X' i) (hX i))
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have h := abs_add_le (toRealMat X' i j) ((X - toRealMat X') i j)
      rwa [Matrix.sub_apply, add_sub_cancel] at h
    -- the error of `X'` in the row of `L`, and the error of the row in `X`
    have hsplit : ∀ j, (v ᵥ* X) j - (toRealMat s.normal * toRealMat X') i j
        = (toRealMat s.normal i ᵥ* (X - toRealMat X')) j
          + ((fun a => v a - toRealMat s.normal i a) ᵥ* X) j := by
      intro j
      have h1 : (toRealMat s.normal * toRealMat X') i j
          = (toRealMat s.normal i ᵥ* toRealMat X') j := rfl
      have h2 : (fun a => v a - toRealMat s.normal i a) = v - toRealMat s.normal i := rfl
      rw [h1, h2, Matrix.vecMul_sub, Matrix.sub_vecMul, Pi.sub_apply, Pi.sub_apply]
      ring
    calc ∑ j, |(v ᵥ* X) j - (toRealMat s.normal * toRealMat X') i j|
        ≤ ∑ j, |(toRealMat s.normal i ᵥ* (X - toRealMat X')) j|
          + ∑ j, |((fun a => v a - toRealMat s.normal i a) ᵥ* X) j| := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun j _ => by rw [hsplit j]; exact abs_add_le _ _
      _ ≤ _ := add_le_add
          ((aux_row_mul _ _ hX).trans ((mul_le_mul_of_nonneg_right hℓ hδ0).trans
            (mul_le_mulUp _ _)))
          ((aux_row_mul _ _ hXrow).trans ((mul_le_mul_of_nonneg_right hL
            ((add_nonneg (aux_max_nonneg _) hδ0).trans (add_le_addUp _ _))).trans
              (mul_le_mulUp _ _)))
  -- 2. the next normals
  set P := Interval.matMul (Interval.point s.normal) (Interval.point M) with hP
  have hvF : toRealMat C i ᵥ* exp ((((l + 1 : ℕ) : ℝ) * toReal Δt) • toRealMat sys.A) = v ᵥ* F := by
    rw [hv, Matrix.vecMul_vecMul, hΦ, hF, ← Matrix.exp_add_of_commute _ _
      ((Commute.refl _).smul_left _ |>.smul_right _), ← add_smul]
    push_cast
    ring_nf
  have hnext : ∑ j, |(v ᵥ* F) j - toRealMat P.inf i j| ≤ toReal
      ((LinearSys.step_backReachNext M T δ γ Δt B cu Gu E cw Gw s).spread i) := by
    simp only [LinearSys.step_backReachNext, Interval.materialiseMat_eq, Interval.materialise_eq]
    refine le_trans ?_ (add_le_addUp _ _)
    refine le_trans ?_ (add_le_add_left (add_le_addUp _ _) _)
    rw [add_assoc]
    refine le_trans ?_ (add_le_add (sum_le_sumUp _) (hgrow F M hM))
    rw [← Finset.sum_add_distrib]
    -- entry by entry: the width of the product
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 := aux_mul_mem (Interval.mem_point s.normal) (Interval.mem_point M) i j
    have h2 := sub_le_subUp (P.sup i j) (P.inf i j)
    have h3 := abs_add_le ((toRealMat s.normal * toRealMat M) i j - toRealMat P.inf i j)
      ((v ᵥ* F) j - (toRealMat s.normal * toRealMat M) i j)
    rw [show (toRealMat s.normal * toRealMat M) i j - toRealMat P.inf i j
      + ((v ᵥ* F) j - (toRealMat s.normal * toRealMat M) i j)
        = (v ᵥ* F) j - toRealMat P.inf i j by ring] at h3
    refine h3.trans (add_le_add ?_ le_rfl)
    exact (abs_of_nonneg (sub_nonneg.mpr h1.1)).le.trans ((sub_le_sub_right h1.2 _).trans h2)
  have hnormal : (LinearSys.step_backReachNext M T δ γ Δt B cu Gu E cw Gw s).normal = P.inf := by
    simp only [LinearSys.step_backReachNext, Interval.materialiseMat_eq, hP]
  refine ⟨by rw [hvF, hnormal]; exact hnext, ?_⟩
  -- 3. the input of the step
  obtain ⟨u, hu, hgain⟩ := aux_gain (B := B) (c := cu) (G := Gu)
    (X := toRealMat s.normal * toRealMat T) (V := Interval.matMul (Interval.point s.normal)
      (Interval.point T)) (ζ := fun i => addUp (mulUp (LinearSys.step_rowNorm s.normal i) δ)
        (mulUp (s.spread i)
          (addUp (maximum FloatOps.zero (maximumOver (LinearSys.step_rowNorm T))) δ)))
    (Interval.matMul_outer _ _ (Interval.mem_point _) (Interval.mem_point _)) i (v := v ᵥ* I)
    ((hgrow I T hT).trans (add_le_addUp _ _))
  -- 4. the disturbance over the step
  set size := LinearSys.step_setSize E cw Gw with hsize
  set J := addUp (maximum
      (LinearSys.step_disturbanceSupport s.normal s.spread E cw Gw size i)
      (LinearSys.step_disturbanceSupport P.inf
        (LinearSys.step_backReachNext M T δ γ Δt B cu Gu E cw Gw s).spread E cw Gw size i))
    (mulUp (mulUp γ (addUp (LinearSys.step_rowNorm s.normal i) (s.spread i))) size) with hJdef
  have hJ : ∀ σ ∈ Icc 0 (toReal Δt), ∀ w ∈ aux_set E cw Gw,
      (-v) ⬝ᵥ (exp (σ • toRealMat sys.A) *ᵥ w) ≤ toReal J := by
    intro σ hσ w hw
    refine (dotProduct_exp_mulVec_le_max_add (toRealMat sys.A) (-v) w hσ).trans ?_
    refine le_trans (add_le_add ?_ ?_) (add_le_addUp _ _)
    · -- the ends
      rw [toReal_maximum]
      refine max_le_max (aux_support i hL hw) ?_
      have h := aux_support i hnext hw
      rwa [neg_dotProduct, ← Matrix.dotProduct_mulVec, ← neg_dotProduct] at h
    · -- the bend
      have hb := aux_bend hΔt hγ
      have hwn : ‖w‖ ≤ toReal size := by
        refine (pi_norm_le_iff_of_nonneg ((mul_nonneg (aux_max_nonneg _)
          (aux_max_nonneg _)).trans (mul_le_mulUp _ _))).mpr fun j => ?_
        rw [Real.norm_eq_abs]
        exact aux_size E cw Gw hw j
      have hvn : ∑ j, |(-v) j| ≤ toReal (addUp (LinearSys.step_rowNorm s.normal i)
          (s.spread i)) := by
        refine le_trans ?_ (add_le_addUp _ _)
        refine le_trans ?_ (add_le_add hℓ hL)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [Pi.neg_apply, abs_neg]
        have h := abs_add_le (toRealMat s.normal i j) (v j - toRealMat s.normal i j)
        rwa [add_sub_cancel] at h
      -- the three factors
      have hb0 : 0 ≤ toReal γ := le_trans (by positivity) hb
      calc toReal Δt ^ 2 / 8 * ((∑ j, |(-v) j|) * (‖toRealMat sys.A‖ ^ 2
              * Real.exp (toReal Δt * ‖toRealMat sys.A‖) * ‖w‖))
          = (toReal Δt ^ 2 / 8 * (‖toRealMat sys.A‖ ^ 2
              * Real.exp (toReal Δt * ‖toRealMat sys.A‖))) * (∑ j, |(-v) j|) * ‖w‖ := by ring
        _ ≤ toReal γ * toReal (addUp (LinearSys.step_rowNorm s.normal i) (s.spread i))
              * toReal size := mul_le_mul (mul_le_mul hb hvn
            (Finset.sum_nonneg fun _ _ => abs_nonneg _) hb0) hwn (norm_nonneg _)
              (mul_nonneg hb0 ((Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hvn))
        _ ≤ _ := (mul_le_mul_of_nonneg_right (mul_le_mulUp _ _)
            ((norm_nonneg _).trans hwn)).trans (mul_le_mulUp _ _)
  -- 5. together
  have hne : (aux_set E cw Gw).Nonempty :=
    ⟨_, 0, ⟨fun _ => by simp, fun _ => by simp⟩, rfl⟩
  obtain ⟨p', hp', ho⟩ := sys.backReach_support_succ hΔt hU hu hW hne hJ hp
  have hoff : (LinearSys.step_backReachNext M T δ γ Δt B cu Gu E cw Gw s).offset i
      = addUp (subUp (s.offset i) (LinearSys.step_inputGain
        (Interval.matMul (Interval.matMul (Interval.point s.normal) (Interval.point T))
          (Interval.point B)) (fun i => addUp (mulUp (LinearSys.step_rowNorm s.normal i) δ)
            (mulUp (s.spread i)
              (addUp (maximum FloatOps.zero (maximumOver (LinearSys.step_rowNorm T))) δ)))
          cu Gu (LinearSys.step_setSize B cu Gu) i)) (mulUp Δt J) := by
    rw [hJdef]
    simp only [LinearSys.step_backReachNext, Interval.materialiseMat_eq, Interval.materialise_eq]
    rfl
  have h1 : v ⬝ᵥ (I *ᵥ u) = (v ᵥ* I) ⬝ᵥ u := Matrix.dotProduct_mulVec v I u
  refine ⟨p', hp', fun q' hq' => (ho q' hq').trans ?_⟩
  rw [hoff]
  refine le_trans ?_ (add_le_addUp _ _)
  refine le_trans ?_ (add_le_add (sub_le_subUp _ _) (mul_le_mulUp _ _))
  exact add_le_add_left (sub_le_sub_left (hgain.trans h1.ge) _) _


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearSys.backReachRowsFloat_sound (sys : LinearSys 𝕋 n) {M T : Mat 𝕋 n n}
    {Δt : 𝕋} {N : ℕ} {C : Mat 𝕋 k n} {d : Vec 𝕋 k} {B : Mat 𝕋 n m} {cu : Vec 𝕋 m}
    {Gu : Mat 𝕋 m p} {E : Mat 𝕋 n r} {cw : Vec 𝕋 r} {Gw : Mat 𝕋 r q}
    (hΔt : 0 ≤ toReal Δt) : -- --- CONCL ---
    ∀ s ∈ LinearSys.backReachRowsFloat sys.A M T Δt N C d B cu Gu E cw Gw,
      (∀ i, 0 ≤ toReal (s.spread i)) ∧
      ∀ x ∈ sys.backReachSetForallExistsExact (S := ExactSet) (Icc 0 (N * toReal Δt))
          ((fun β : Vec ℝ p => toRealMat B *ᵥ (toRealVec cu + toRealMat Gu *ᵥ β)) '' Icc (-1) 1)
          ((fun β : Vec ℝ q => toRealMat E *ᵥ (toRealVec cw + toRealMat Gw *ᵥ β)) '' Icc (-1) 1)
          {x | ∀ i, (toRealMat C *ᵥ x) i ≤ toReal (d i)} (N * toReal Δt), ∀ i,
        toRealMat s.normal i ⬝ᵥ x ≤ toReal (s.offset i) + toReal (s.spread i) * ‖x‖ ∧
        toRealMat C i ⬝ᵥ (exp (((N : ℝ) * toReal Δt) • toRealMat sys.A) *ᵥ x)
          ≤ toReal (s.offset i) := by -- --- PROOF ---
  intro s hR
  simp only [LinearSys.backReachRowsFloat, Option.mem_def, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hR
  obtain ⟨δ, hδ, γ, hγ, rfl⟩ := hR
  set δ' := sumUp fun _ : Fin n => δ with hδ'
  set U := aux_set B cu Gu with hU
  set W := aux_set E cw Gw with hW
  set A := toRealMat sys.A with hA
  -- 1. the matrices of a step, row by row
  have hdist := LinearSys.sampledDistanceFloat_sound (q := n) _ _ _ _ hδ
  have hrow : ∀ (X : Mat ℝ n n), (∀ i j, |X i j| ≤ toReal δ) → ∀ i, ∑ j, |X i j| ≤ toReal δ' :=
    fun X hX i => (Finset.sum_le_sum fun j _ => hX i j).trans (sum_le_sumUp _)
  have hM := hrow (exp (toReal Δt • A) - toRealMat M) fun i j => by
    have h := hdist.1 i j
    rw [Fin.addCases_left] at h
    rwa [Matrix.sub_apply, abs_sub_comm]
  have hδ0 : 0 ≤ toReal δ' :=
    (Finset.sum_nonneg fun i _ => (abs_nonneg _).trans (hdist.1 i i)).trans (sum_le_sumUp _)
  have hone : toRealMat (diagonalBlock fun _ : Fin n => (FloatOps.one : 𝕋)) = 1 := by
    ext i j
    by_cases h : i = j
    · subst h; simp [toRealMat, diagonalBlock, toReal_one]
    · simp [toRealMat, diagonalBlock, h, toReal_zero]
  have hT := hrow (CORALean.Real.MatExp.expIntegral A (toReal Δt) - toRealMat T) fun i j => by
    have h := hdist.2 i j
    rw [Fin.addCases_right, hone, Matrix.mul_one] at h
    rwa [Matrix.sub_apply, abs_sub_comm]
  -- 2. the sets are bounded and not empty
  have hbdd : ∀ {a b : ℕ} (F : Mat 𝕋 n a) (c : Vec 𝕋 a) (G : Mat 𝕋 a b),
      Bornology.IsBounded (aux_set F c G) := fun F c G =>
    (isCompact_Icc.image (by fun_prop)).isBounded
  have hne : ∀ {a b : ℕ} (F : Mat 𝕋 n a) (c : Vec 𝕋 a) (G : Mat 𝕋 a b),
      (aux_set F c G).Nonempty := fun F c G =>
    ⟨_, 0, ⟨fun _ => by simp, fun _ => by simp⟩, rfl⟩
  -- 3. the rows after every step
  set step := LinearSys.step_backReachNext M T δ' γ Δt B cu Gu E cw Gw with hstep
  have hinv : ∀ l : ℕ, aux_holds sys U W (toReal Δt) C d l
      (step^[l] ⟨C, fun _ => FloatOps.zero, d⟩) := by
    intro l
    induction l with
    | zero =>
      intro i
      have h0 : ∀ V : Set (Vec ℝ n), Bornology.IsBounded V → V.Nonempty →
          sys.inputReach (S := ExactSet) V ((0 : ℕ) * toReal Δt) = {0} := fun V hV hVne =>
        (sys.propagateInputSolution_inputReach (S := ExactSet) hΔt hV hVne 0).symm
      refine ⟨by simp [toReal_zero], 0, by rw [h0 U (hbdd _ _ _) (hne _ _ _)]; rfl, ?_⟩
      intro q' hq'
      rw [h0 W (hbdd _ _ _) (hne _ _ _), Set.mem_singleton_iff] at hq'
      simp [hq']
    | succ l ih =>
      rw [Function.iterate_succ_apply']
      exact aux_next hΔt hγ hδ0 hM hT (hbdd _ _ _) (hbdd _ _ _) ih
  -- the rows after all steps
  set s := step^[N] ⟨C, fun _ => FloatOps.zero, d⟩ with hs
  have hN : aux_holds sys U W (toReal Δt) C d N s := hinv N
  clear_value s
  refine ⟨fun i => (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans (hN i).1, ?_⟩
  -- 4. a state of the exact set holds the computed rows up to their error
  intro x hx
  replace hx := (sys.backReachSetForallExistsExact_eq (S := ExactSet) U W _
    (mul_nonneg (Nat.cast_nonneg N) hΔt) (hbdd B cu Gu) (hbdd E cw Gw)).subset hx
  obtain ⟨y, hy, hxdef⟩ := hx
  change (exp ((-(N * toReal Δt)) • A)).mulVecLin y = x at hxdef
  have hxy : exp (((N : ℝ) * toReal Δt) • A) *ᵥ x = y := by
    rw [← hxdef, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← Matrix.exp_add_of_commute _ _
      ((Commute.refl A).smul_left _ |>.smul_right _), ← add_smul]
    simp
  intro i
  obtain ⟨hL, p', hp', ho⟩ := hN i
  -- the target point that the disturbance reaches
  obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp (hy p' hp')
  have h1 := ho (-b) (Set.mem_neg.mp hb)
  have h2 : toRealMat C i ⬝ᵥ a ≤ toReal (d i) := ha i
  have h3 : y = a + b - p' := by rw [hab]; abel
  rw [dotProduct_neg] at h1
  have hCy : toRealMat C i ⬝ᵥ y ≤ toReal (s.offset i) := by
    rw [h3, dotProduct_sub, dotProduct_add]
    linarith
  refine ⟨?_, (congrArg (toRealMat C i ⬝ᵥ ·) hxy).le.trans hCy⟩
  -- the error of the normal
  have h4 : (toRealMat C i ᵥ* exp (((N : ℝ) * toReal Δt) • A)) ⬝ᵥ x = toRealMat C i ⬝ᵥ y := by
    rw [← Matrix.dotProduct_mulVec, hxy]
  have h5 := aux_dot_le (fun j => (toRealMat C i ᵥ* exp (((N : ℝ) * toReal Δt) • A)) j
    - toRealMat s.normal i j) x fun j => norm_le_pi_norm x j
  have h6 : (fun j => (toRealMat C i ᵥ* exp (((N : ℝ) * toReal Δt) • A)) j
      - toRealMat s.normal i j) ⬝ᵥ x = toRealMat C i ⬝ᵥ y - toRealMat s.normal i ⬝ᵥ x := by
    rw [← h4, ← sub_dotProduct]; rfl
  rw [h6] at h5
  have h7 := h5.trans (mul_le_mul_of_nonneg_right hL (norm_nonneg x))
  have h8 := (abs_le.mp h7).1
  linarith

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
