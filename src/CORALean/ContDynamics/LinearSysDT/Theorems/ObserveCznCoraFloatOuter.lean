module

public import CORALean.ContDynamics.LinearSysDT.Operations.ObserveCznCoraFloat
public import CORALean.ContDynamics.LinearSysDT.Theorems.StripWidthsCoraFloatLe
public import CORALean.ContSet.ConZonotope.Float.Theorems.Basic
public import CORALean.ContSet.ConZonotope.Float.Theorems.ConIntersectOuter
public import CORALean.ContSet.ConZonotope.Float.Theorems.IntersectStripOuter
public import CORALean.ContSet.ConZonotope.Float.Theorems.MtimesOuter
public import CORALean.ContSet.ConZonotope.Float.Theorems.PlusOuter
public import CORALean.ContSet.ConZonotope.Float.Theorems.ReduceOuter
public import CORALean.ContSet.Conversion.Float.Theorems.ZonotopeConZonotopeContains
public import CORALean.ContSet.Interval.Float.Theorems.MemPoint
public import CORALean.ContSet.Interval.Float.Theorems.MinusOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.MemPointIn
public import CORALean.ContSet.Zonotope.Float.Theorems.MtimesOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.PlusOuter

@[expose] public section

/-!
# CORA.cpp's observers in constrained zonotopes hold the state

With `y(k) = C x(k) + v(k)`, `v(k)` in `V`, the output of the state lies in `y(k) - V`, which CZN-A
intersects with, and in the strips around `y(k) - c_V`, which CZN-B cuts at any gain [1]. So every
cut keeps the state, the prediction `A R + d(k) + W` holds the next one and the reduction keeps it:
by induction every estimate holds the state. The boxes of the data are those of
`LinearSysDT.observeDataCoraFloat_mem`.

## Inputs
* `A` – the state matrix
* `C` – the output matrix
* `gain` – none for CZN-A, the gain of every step for CZN-B
* `X₀` – the initial set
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

* [1] [J. K. Scott, D. M. Raimondo, G. R. Marseglia and R. D. Braatz. "Constrained zonotopes: A new
      tool for set-based estimation and fault detection". Automatica,
      2016.](../../../../../references/2016/scott-automatica-constrained-zonotopes.md)
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Matrix CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n p : ℕ}

namespace LinearSysDT


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The cut of a step keeps the state whose measurement lies in the box. -/
private theorem aux_cznCut (C : Mat 𝕋 p n) (V : Zonotope (Vec 𝕋 p))
    (gain : Option (ℕ → Mat 𝕋 n p)) (k : ℕ) (R : ConZonotope 𝕋 (Vec 𝕋 n))
    (Y : Interval (Vec 𝕋 p)) {x : Vec ℝ n} {v : Vec ℝ p} (hx : x ∈ R.toSet) (hv : v ∈ V.toSet)
    (hY : toRealMat C *ᵥ x + v ∈ Y.toSet) : -- --- CONCL ---
    x ∈ (step_cznCutFloat C V gain k R Y).toSet := by -- --- PROOF ---
  cases gain with
  | none =>
    refine ConZonotope.conIntersect_outer R _ C ⟨hx, Zonotope.conZonotope_contains _ ?_⟩
    have hneg : toRealMat (fun i j : Fin p => if i = j then neg (one : 𝕋) else zero) = -1 := by
      ext i j
      by_cases hij : i = j <;> simp [toRealMat, hij, toReal_neg, toReal_one,
        toReal_zero]
    refine Zonotope.plus_outer _ _ ⟨_, Zonotope.mem_pointIn Y hY, _,
      Zonotope.mtimes_outer _ V ⟨v, hv, rfl⟩, ?_⟩
    show toRealMat C *ᵥ x + v + toRealMat (fun i j : Fin p => if i = j then neg (one : 𝕋)
      else zero) *ᵥ v = toRealMat C *ᵥ x
    rw [hneg, Matrix.neg_mulVec, Matrix.one_mulVec]
    abel
  | some L =>
    -- the strips around the upper end of the box of `y - c_V` hold the output
    refine ConZonotope.intersectStrip_outer R C _ _ (L k) ⟨hx, fun i => ?_⟩
    set m := Y.minus (Interval.point V.c) with hm
    have hmem : toRealMat C *ᵥ x + v - toRealVec V.c ∈ m.toSet :=
      Interval.minus_outer _ _ (Set.sub_mem_sub hY (Interval.mem_point V.c))
    have hb : toReal (m.inf i) ≤ (toRealMat C *ᵥ x) i + v i - toReal (V.c i) ∧
        (toRealMat C *ᵥ x) i + v i - toReal (V.c i) ≤ toReal (m.sup i) := hmem i
    have hw : toReal (m.sup i) - toReal (m.inf i) ≤ toReal (subUp (m.sup i) (m.inf i)) :=
      sub_le_subUp _ _
    have hn := LinearSysDT.stripWidthsCoraFloat_le V hv i
    refine le_trans ?_ (add_le_addUp _ _)
    rw [abs_le] at hn ⊢
    constructor <;> linarith [hn.1, hn.2, hb.1, hb.2]

/-- The estimates after the first hold the states after the first. -/
private theorem aux_cznRun (A : Mat 𝕋 n n)
    (cut : ℕ → ConZonotope 𝕋 (Vec 𝕋 n) → Interval (Vec 𝕋 p) → ConZonotope 𝕋 (Vec 𝕋 n))
    (W : Zonotope (Vec 𝕋 n)) (ρ : ℕ) (x w : ℕ → Vec ℝ n) (z : ℕ → Vec ℝ p)
    (hw : ∀ k, w k ∈ W.toSet)
    (hcut : ∀ (j k : ℕ) (R : ConZonotope 𝕋 (Vec 𝕋 n)) (Y : Interval (Vec 𝕋 p)), x j ∈ R.toSet →
      z j ∈ Y.toSet → x j ∈ (cut k R Y).toSet) : -- --- CONCL ---
    ∀ (yd : List (Interval (Vec 𝕋 p) × Interval (Vec 𝕋 n))) (j k : ℕ)
      (R : ConZonotope 𝕋 (Vec 𝕋 n)), x j ∈ R.toSet →
      (∀ i Y δ, yd[i]? = some (Y, δ) → z (j + i + 1) ∈ Y.toSet ∧
        x (j + i + 1) - (toRealMat A *ᵥ x (j + i) + w (j + i)) ∈ δ.toSet) →
      ∀ i R', (step_cznRunFloat A cut W ρ k R yd)[i]? = some R' →
        x (j + i + 1) ∈ R'.toSet := by -- --- PROOF ---
  -- by induction over the measurements left
  intro yd
  induction yd with
  | nil => intro j k R _ _ i R' h; simp [step_cznRunFloat] at h
  | cons yd₀ rest ih =>
    obtain ⟨Y, δ⟩ := yd₀
    intro j k R hR hyd i R' h
    obtain ⟨hz, hδ⟩ := hyd 0 Y δ rfl
    -- the prediction `A R + δ + W` holds the next state, and so do its cut and its reduction
    have hpred : x (j + 1) ∈ (((ConZonotope.mtimes A R).plus
        (Zonotope.pointIn δ).conZonotope).plus W.conZonotope).toSet := by
      refine ConZonotope.plus_outer _ _ ⟨_, ConZonotope.plus_outer _ _
        ⟨_, ConZonotope.mtimes_outer A R ⟨_, hR, rfl⟩, _,
          Zonotope.conZonotope_contains _ (Zonotope.mem_pointIn δ hδ), rfl⟩,
        _, Zonotope.conZonotope_contains _ (hw j), ?_⟩
      show toRealMat A *ᵥ x j + (x (j + 1) - (toRealMat A *ᵥ x j + w j)) + w j = x (j + 1)
      abel
    -- the estimate `R₁` of the step, and the rest of the run from it
    rw [step_cznRunFloat] at h
    simp only [ConZonotope.materialise_eq] at h
    set R₁ := (cut k (((ConZonotope.mtimes A R).plus (Zonotope.pointIn δ).conZonotope).plus
      W.conZonotope) Y).reduce ρ with hR₁
    have h1 : x (j + 1) ∈ R₁.toSet := ConZonotope.reduce_outer _ _ (hcut _ _ _ _ hpred hz)
    cases i with
    | zero =>
      obtain rfl : R₁ = R' := by simpa using h
      exact h1
    | succ i =>
      have h2 := ih (j + 1) (k + 1) R₁ h1 (fun i Y δ hi => by
        have := hyd (i + 1) Y δ hi
        rwa [show j + (i + 1) = j + 1 + i by omega] at this) i R' (by simpa using h)
      rwa [show j + (i + 1) + 1 = j + 1 + i + 1 by omega]

end LinearSysDT


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearSysDT.observeCznCoraFloat_outer (A : Mat 𝕋 n n) (C : Mat 𝕋 p n)
    (gain : Option (ℕ → Mat 𝕋 n p)) (X₀ : ConZonotope 𝕋 (Vec 𝕋 n)) (W : Zonotope (Vec 𝕋 n))
    (V : Zonotope (Vec 𝕋 p)) (ρ : ℕ) (y : List (Interval (Vec 𝕋 p)))
    (d : List (Interval (Vec 𝕋 n))) (x w : ℕ → Vec ℝ n) (v : ℕ → Vec ℝ p) (h0 : x 0 ∈ X₀.toSet)
    (hw : ∀ k, w k ∈ W.toSet) (hv : ∀ k, v k ∈ V.toSet)
    (hstep : ∀ k δ, d[k]? = some δ → x (k + 1) - (toRealMat A *ᵥ x k + w k) ∈ δ.toSet)
    (hy : ∀ k Y, y[k]? = some Y → toRealMat C *ᵥ x k + v k ∈ Y.toSet) (k : ℕ)
    (R : ConZonotope 𝕋 (Vec 𝕋 n))
    (hR : (LinearSysDT.observeCznCoraFloat A C gain X₀ W V ρ y d)[k]? =
      some R) : -- --- CONCL ---
    x k ∈ R.toSet := by -- --- PROOF ---
  have hcut : ∀ (j k : ℕ) (Z : ConZonotope 𝕋 (Vec 𝕋 n)) (Y : Interval (Vec 𝕋 p)),
      x j ∈ Z.toSet → toRealMat C *ᵥ x j + v j ∈ Y.toSet →
      x j ∈ (LinearSysDT.step_cznCutFloat C V gain k Z Y).toSet :=
    fun j k Z Y hZ hY => LinearSysDT.aux_cznCut C V gain k Z Y hZ (hv j) hY
  -- the first estimate, then the run from it
  cases y with
  | nil => simp [LinearSysDT.observeCznCoraFloat] at hR
  | cons y₀ ys =>
    have h1 : x 0 ∈ (ConZonotope.materialise
        (LinearSysDT.step_cznCutFloat C V gain 0 X₀ y₀)).toSet := by
      rw [ConZonotope.materialise_eq]
      exact hcut 0 0 X₀ y₀ h0 (hy 0 y₀ rfl)
    cases k with
    | zero =>
      obtain rfl := Option.some.inj hR
      exact h1
    | succ k =>
      have h2 := LinearSysDT.aux_cznRun A _ W ρ x w (fun j => toRealMat C *ᵥ x j + v j) hw hcut
        (ys.zip d) 0 1 _ h1 (fun i Y δ hi => ?_) k R hR
      · simpa using h2
      · obtain ⟨hY, hδ⟩ := List.getElem?_zip_eq_some.mp hi
        rw [Nat.zero_add]
        exact ⟨hy (i + 1) Y hY, hstep i δ hδ⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
