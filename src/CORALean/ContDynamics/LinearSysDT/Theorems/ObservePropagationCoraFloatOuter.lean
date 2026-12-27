module

public import CORALean.ContDynamics.LinearSysDT.Operations.ObservePropagationCoraFloat
public import CORALean.ContDynamics.LinearSysDT.Theorems.ErrMatFloatMem
public import CORALean.ContSet.Interval.Float.Theorems.MemPoint
public import CORALean.ContSet.Interval.Float.Theorems.MtimesIntervalMatOuter
public import CORALean.ContSet.Interval.Float.Theorems.PlusOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.Basic
public import CORALean.ContSet.Zonotope.Float.Theorems.MemPointIn
public import CORALean.ContSet.Zonotope.Float.Theorems.MtimesIntervalMatStoredOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.MtimesOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.PlusOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.ReduceGirardOuter

@[expose] public section

/-!
# CORA.cpp's intersection-free observers hold the state

With the measurement `y = C x + v` the next state is `(A - L C) x + (δ + L y) + (-L) v + w`, `δ` the
known part of the step [1, Eq. 6]. Each term lies in the set that the step adds, at every gain, and
Girard's reduction is outer, so by induction every estimate holds the state.
`LinearSysDT.observeDataCoraFloat_mem` gives the hypotheses about the boxes.

## Inputs
* `A` – the state matrix
* `C` – the output matrix
* `L` – the gain of each step
* `X₀` – the initial zonotope
* `W` – the disturbance zonotope
* `V` – the noise zonotope
* `ρ` – the order of the estimates
* `y` – boxes of the measurements
* `d` – boxes of the known parts of the steps
* `x` – the true states
* `w` – the true disturbances
* `v` – the true noises
* `k` – step
* `R` – the estimate `k`

## Hypotheses
* `h0` – the start lies in `X₀`
* `hw` – the disturbances lie in `W`
* `hv` – the noises lie in `V`
* `hstep` – the known part of a step lies in its box
* `hy` – the measurement of a step lies in its box
* `hR` – `R` is the estimate `k`

## Conclusion
* the state at step `k` lies in the estimate `k`

## References

* [1] [M. Althoff. "Guaranteed State Estimation in CORA 2021". 8th International Workshop on Applied
      Verification of Continuous and Hybrid Systems (ARCH21),
      2021.](../../../../../references/2021/althoff-arch-state-estimation.md)
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Matrix CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n p : ℕ}

namespace LinearSysDT


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- One step holds the next state. -/
private theorem aux_propagate (A : Mat 𝕋 n n) (C : Mat 𝕋 p n) (L : Mat 𝕋 n p)
    (W : Zonotope (Vec 𝕋 n)) (V : Zonotope (Vec 𝕋 p)) (R : Zonotope (Vec 𝕋 n))
    (Y : Interval (Vec 𝕋 p)) (δ : Interval (Vec 𝕋 n)) {x x' w : Vec ℝ n} {v : Vec ℝ p}
    (hx : x ∈ R.toSet) (hw : w ∈ W.toSet) (hv : v ∈ V.toSet)
    (hδ : x' - (toRealMat A *ᵥ x + w) ∈ δ.toSet)
    (hy : toRealMat C *ᵥ x + v ∈ Y.toSet) : -- --- CONCL ---
    x' ∈ (step_propagateCoraFloat A C L W V R Y δ).toSet := by -- --- PROOF ---
  -- the known part `δ + L y`
  have hknown : (x' - (toRealMat A *ᵥ x + w)) + toRealMat L *ᵥ (toRealMat C *ᵥ x + v) ∈
      (δ.plus (Interval.mtimesIntervalMat (Interval.point L) Y)).materialise.toSet := by
    rw [Interval.materialise_eq]
    exact Interval.plus_outer _ _ (Set.add_mem_add hδ (Interval.mtimesIntervalMat_outer _ _
      (Set.mem_iUnion₂.mpr ⟨_, Interval.mem_point L, _, hy, rfl⟩)))
  have hM : toRealMat A - toRealMat L * toRealMat C ∈
      (LinearSysDT.errMatFloat A L C).materialiseMat.toSet := by
    rw [Interval.materialiseMat_eq]
    exact LinearSysDT.errMatFloat_mem A L C
  refine Zonotope.plus_outer _ _ ⟨_, Zonotope.plus_outer _ _ ⟨_, Zonotope.plus_outer _ _
    ⟨_, Zonotope.mtimesIntervalMatStored_outer _ _ hM hx, _, Zonotope.mem_pointIn _ hknown, rfl⟩,
    _, Zonotope.mtimes_outer (-L) V ⟨v, hv, rfl⟩, rfl⟩, w, hw, ?_⟩
  -- the four terms add up to the next state
  have hneg : toRealMat (-L) = -toRealMat L := toRealMat_neg _
  show ((toRealMat A - toRealMat L * toRealMat C) *ᵥ x + ((x' - (toRealMat A *ᵥ x + w)) +
    toRealMat L *ᵥ (toRealMat C *ᵥ x + v))) + toRealMat (-L) *ᵥ v + w = x'
  rw [hneg, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_add, Matrix.neg_mulVec]
  abel

/-- The estimates after the first hold the states after the first. -/
private theorem aux_runPropagation (A : Mat 𝕋 n n) (C : Mat 𝕋 p n) (L : ℕ → Mat 𝕋 n p)
    (W : Zonotope (Vec 𝕋 n)) (V : Zonotope (Vec 𝕋 p)) (ρ : ℕ) (x w : ℕ → Vec ℝ n)
    (v : ℕ → Vec ℝ p) (hw : ∀ k, w k ∈ W.toSet) (hv : ∀ k, v k ∈ V.toSet) : -- --- CONCL ---
    ∀ (yd : List (Interval (Vec 𝕋 p) × Interval (Vec 𝕋 n))) (j : ℕ) (R : Zonotope (Vec 𝕋 n)),
      x j ∈ R.toSet →
      (∀ i Y δ, yd[i]? = some (Y, δ) → toRealMat C *ᵥ x (j + i) + v (j + i) ∈ Y.toSet ∧
        x (j + i + 1) - (toRealMat A *ᵥ x (j + i) + w (j + i)) ∈ δ.toSet) →
      ∀ i R', (step_runPropagationCoraFloat A C L W V ρ j R yd)[i]? = some R' →
        x (j + i + 1) ∈ R'.toSet := by -- --- PROOF ---
  intro yd
  induction yd with
  | nil => intro j R _ _ i R' h; simp [step_runPropagationCoraFloat] at h
  | cons yd₀ rest ih =>
    obtain ⟨Y, δ⟩ := yd₀
    intro j R hR hyd i R' h
    obtain ⟨hz, hδ⟩ := hyd 0 Y δ rfl
    rw [step_runPropagationCoraFloat] at h
    simp only [Zonotope.materialise_eq] at h
    -- the estimate `R₁` of the step, and the rest of the run from it
    set R₁ := Zonotope.reduceGirard (step_propagateCoraFloat A C (L j) W V R Y δ) ρ with hR₁
    have h1 : x (j + 1) ∈ R₁.toSet := Zonotope.reduceGirard_outer _ _
      (aux_propagate A C (L j) W V R Y δ hR (hw j) (hv j) hδ hz)
    cases i with
    | zero =>
      obtain rfl : R₁ = R' := by simpa using h
      exact h1
    | succ i =>
      have h2 := ih (j + 1) R₁ h1 (fun i Y δ hi => by
        have := hyd (i + 1) Y δ hi
        rwa [show j + (i + 1) = j + 1 + i by omega] at this) i R' (by simpa using h)
      rwa [show j + (i + 1) + 1 = j + 1 + i + 1 by omega]

end LinearSysDT


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearSysDT.observePropagationCoraFloat_outer (A : Mat 𝕋 n n) (C : Mat 𝕋 p n)
    (L : ℕ → Mat 𝕋 n p) (X₀ W : Zonotope (Vec 𝕋 n)) (V : Zonotope (Vec 𝕋 p)) (ρ : ℕ)
    (y : List (Interval (Vec 𝕋 p))) (d : List (Interval (Vec 𝕋 n))) (x w : ℕ → Vec ℝ n)
    (v : ℕ → Vec ℝ p) (h0 : x 0 ∈ X₀.toSet) (hw : ∀ k, w k ∈ W.toSet) (hv : ∀ k, v k ∈ V.toSet)
    (hstep : ∀ k δ, d[k]? = some δ → x (k + 1) - (toRealMat A *ᵥ x k + w k) ∈ δ.toSet)
    (hy : ∀ k Y, y[k]? = some Y → toRealMat C *ᵥ x k + v k ∈ Y.toSet) (k : ℕ)
    (R : Zonotope (Vec 𝕋 n))
    (hR : (LinearSysDT.observePropagationCoraFloat A C L X₀ W V ρ y d)[k]? =
      some R) : -- --- CONCL ---
    x k ∈ R.toSet := by -- --- PROOF ---
  cases k with
  | zero =>
    obtain rfl := Option.some.inj hR
    exact h0
  | succ k =>
    have h := LinearSysDT.aux_runPropagation A C L W V ρ x w v hw hv (y.zip d) 0 X₀ h0
      (fun i Y δ hi => ?_) k R hR
    · simpa using h
    · obtain ⟨hY, hδ⟩ := List.getElem?_zip_eq_some.mp hi
      rw [Nat.zero_add]
      exact ⟨hy i Y hY, hstep i δ hδ⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
