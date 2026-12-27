module

public import CORALean.ContDynamics.LinearSysDT.Operations.ObserveIntervalCoraFloat
public import CORALean.ContDynamics.LinearSysDT.Theorems.ErrMatFloatMem
public import CORALean.ContSet.Interval.Float.Theorems.MemPoint
public import CORALean.ContSet.Interval.Float.Theorems.MinusOuter
public import CORALean.ContSet.Interval.Float.Theorems.MtimesIntervalMatOuter
public import CORALean.ContSet.Interval.Float.Theorems.OriginExact
public import CORALean.ContSet.Interval.Float.Theorems.PlusOuter
public import CORALean.ContSet.Interval.Float.Theorems.SubMemResidual
public import CORALean.ContSet.Zonotope.Float.Theorems.Basic
public import CORALean.ContSet.Zonotope.Float.Theorems.MtimesIntervalMatStoredOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.MtimesOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.PlusOuter

@[expose] public section

/-!
# CORA.cpp's interval observer holds the state

The error `x - x̂` of the observer goes through `M = A - L C` and gains `w - L v` in every step
[1, Alg. 1], and the point `x̂` is stored with a rounding error that a box holds. So the error is a
point of `E₀` plus one point of each earlier error set `M^j (W - L V)`, and the sums `c` and `r`
hold the sum of the latter: `x` lies in the box around `x̂ + c` of the half-width `r` plus the reach
of `E₀`. `LinearSysDT.observeDataCoraFloat_mem` gives the hypotheses about the boxes.

## Inputs
* `A` – the state matrix
* `C` – the output matrix
* `L` – the gain
* `X₀` – the initial zonotope
* `W` – the disturbance zonotope
* `V` – the noise zonotope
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

/-- A product of a member of an interval matrix and a member of a box. -/
private theorem aux_mem_mul {a b : ℕ} {IM : Interval (Mat 𝕋 a b)} {J : Interval (Vec 𝕋 b)}
    {M : Mat ℝ a b} {u : Vec ℝ b} (hM : M ∈ IM.toSet) (hu : u ∈ J.toSet) :
    M *ᵥ u ∈ (Interval.mtimesIntervalMat IM J).toSet :=
  Interval.mtimesIntervalMat_outer _ _ (Set.mem_iUnion₂.mpr ⟨M, hM, _, hu, rfl⟩)

/-- The radius of the box of a zonotope holds a member about the center. -/
private theorem aux_boxRadius (Z : Zonotope (Vec 𝕋 n)) {z : Vec ℝ n} (hz : z ∈ Z.toSet)
    (i : Fin n) : -- --- CONCL ---
    |z i - toReal (Z.c i)| ≤ toReal (step_boxRadiusCoraFloat Z i) := by -- --- PROOF ---
  obtain ⟨_, ⟨β, hβ, rfl⟩, e, he, rfl⟩ := hz
  have he' : |e i| ≤ toReal (Z.I_error.normMag i) := by
    have h : toReal (Z.I_error.inf i) ≤ e i ∧ e i ≤ toReal (Z.I_error.sup i) := he i
    simp only [Interval.normMag, toReal_maximum, toReal_absolute]
    exact abs_le_max_abs_abs h.1 h.2
  have hG : |∑ l : Fin Z.h, β l * toReal (Z.G l i)| ≤
      toReal (sumUp fun l => absolute (Z.G l i)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (sum_le_sumUp _))
    refine Finset.sum_le_sum fun l _ => ?_
    rw [toReal_absolute, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hβ l)
  refine le_trans ?_ ((add_le_add hG he').trans (add_le_addUp _ _))
  have : ((toRealVec Z.c + ∑ l : Fin Z.h, β l • toRealVec (Z.G l)) + e) i - toReal (Z.c i) =
      ∑ l : Fin Z.h, β l * toReal (Z.G l i) + e i := by
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, toRealVec]
    ring
  exact (congrArg abs this).le.trans (abs_add_le _ _)

/-- The estimate holds the state: the point `x̂`, a point `a` of `E₀` and a point `b` that the sums
hold. -/
private theorem aux_estimate {s : ObserveIntervalStateCora 𝕋 n} {a b c : Vec ℝ n}
    (ha : a ∈ s.E₀.toSet) (hc : c ∈ s.c.toSet)
    (hbc : ∀ i, |b i - c i| ≤ toReal (s.r i)) : -- --- CONCL ---
    toRealVec s.x + a + b ∈ (step_estimateCoraFloat s).toSet := by -- --- PROOF ---
  intro i
  have h1 : toReal (((Interval.point s.x).plus s.c).inf i) ≤ toReal (s.x i) + c i ∧
      toReal (s.x i) + c i ≤ toReal (((Interval.point s.x).plus s.c).sup i) :=
    Interval.plus_outer _ _ (Set.add_mem_add (Interval.mem_point s.x) hc) i
  -- the half-width bounds the part of `E₀` and the part of the sums
  have h2 := aux_boxRadius s.E₀ ha i
  have h3 : |a i| ≤ toReal (step_boxRadiusCoraFloat s.E₀ i) + |toReal (s.E₀.c i)| := by
    have := abs_add_le (a i - toReal (s.E₀.c i)) (toReal (s.E₀.c i))
    rw [sub_add_cancel] at this
    linarith
  have hw₁ := add_le_addUp (s.r i) (step_boxRadiusCoraFloat s.E₀ i)
  have hw₂ := add_le_addUp (addUp (s.r i) (step_boxRadiusCoraFloat s.E₀ i)) (absolute (s.E₀.c i))
  rw [toReal_absolute] at hw₂
  have hlo := subDown_le_sub (((Interval.point s.x).plus s.c).inf i)
    (addUp (addUp (s.r i) (step_boxRadiusCoraFloat s.E₀ i)) (absolute (s.E₀.c i)))
  have hhi := add_le_addUp (((Interval.point s.x).plus s.c).sup i)
    (addUp (addUp (s.r i) (step_boxRadiusCoraFloat s.E₀ i)) (absolute (s.E₀.c i)))
  have h5 := abs_le.mp (hbc i)
  have h6 := abs_le.mp h3
  show toReal (subDown _ _ : 𝕋) ≤ toReal (s.x i) + a i + b i ∧
    toReal (s.x i) + a i + b i ≤ toReal (addUp _ _ : 𝕋)
  exact ⟨hlo.trans (by linarith [h1.1, h5.1, h6.1]),
    le_trans (by linarith [h1.2, h5.2, h6.2]) hhi⟩

/-- An error of a zonotope and one more, in the sum of their boxes. -/
private theorem aux_plusError (Z : Zonotope (Vec 𝕋 n)) (J : Interval (Vec 𝕋 n)) {z ρ : Vec ℝ n}
    (hz : z ∈ Z.toSet) (hρ : ρ ∈ J.toSet) :
    z + ρ ∈ ({ Z with I_error := Z.I_error.plus J } : Zonotope (Vec 𝕋 n)).toSet := by
  obtain ⟨t, ht, e, he, rfl⟩ := hz
  exact ⟨t, ht, e + ρ, Interval.plus_outer _ _ (Set.add_mem_add he hρ), (add_assoc _ _ _).symm⟩

/-- The next point `x̂'` and the next error: `A x̂ + δ + L (y - C x̂)` is `x̂'` plus a rounding
error `ρ`, and the state is `x̂' + (M a + ρ) + (w - L v) + M b`. -/
private theorem aux_advance (A : Mat 𝕋 n n) (C : Mat 𝕋 p n) (L : Mat 𝕋 n p)
    (Y : Interval (Vec 𝕋 p)) (δ : Interval (Vec 𝕋 n)) (s : ObserveIntervalStateCora 𝕋 n)
    {x x' a b w : Vec ℝ n} {v : Vec ℝ p} (ha : a ∈ s.E₀.toSet) (hx : x = toRealVec s.x + a + b)
    (hδ : x' - (toRealMat A *ᵥ x + w) ∈ δ.toSet)
    (hy : toRealMat C *ᵥ x + v ∈ Y.toSet) : -- --- CONCL ---
    let s' := step_advanceCoraFloat A C (LinearSysDT.errMatFloat A L C).materialiseMat L Y δ s
    ∃ a' ∈ s'.E₀.toSet, x' = toRealVec s'.x + a' + ((toRealMat A - toRealMat L * toRealMat C) *ᵥ b
      + (w - toRealMat L *ᵥ v)) := by -- --- PROOF ---
  intro s'
  set M := toRealMat A - toRealMat L * toRealMat C with hMdef
  have hM : M ∈ (LinearSysDT.errMatFloat A L C).materialiseMat.toSet := by
    rw [Interval.materialiseMat_eq]
    exact LinearSysDT.errMatFloat_mem A L C
  -- the point `N` that `x̂'` rounds
  set N : Vec ℝ n := (toRealMat A *ᵥ toRealVec s.x + (x' - (toRealMat A *ᵥ x + w))) +
    toRealMat L *ᵥ ((toRealMat C *ᵥ x + v) - toRealMat C *ᵥ toRealVec s.x) with hN
  have hNmem : N ∈ (((Interval.mtimesIntervalMat (Interval.point A) (Interval.point s.x)).plus
      δ).plus (Interval.mtimesIntervalMat (Interval.point L) (Y.minus
        (Interval.mtimesIntervalMat (Interval.point C) (Interval.point s.x))))).toSet :=
    Interval.plus_outer _ _ (Set.add_mem_add (Interval.plus_outer _ _ (Set.add_mem_add
      (aux_mem_mul (Interval.mem_point A) (Interval.mem_point s.x)) hδ))
      (aux_mem_mul (Interval.mem_point L) (Interval.minus_outer _ _ (Set.sub_mem_sub hy
        (aux_mem_mul (Interval.mem_point C) (Interval.mem_point s.x))))))
  have hs' : s'.x = (((Interval.mtimesIntervalMat (Interval.point A) (Interval.point s.x)).plus
      δ).plus (Interval.mtimesIntervalMat (Interval.point L) (Y.minus
        (Interval.mtimesIntervalMat (Interval.point C) (Interval.point s.x))))).inf := by
    simp only [s', step_advanceCoraFloat, Interval.materialise_eq]
  refine ⟨M *ᵥ a + (N - toRealVec s'.x), ?_, ?_⟩
  · simp only [s', step_advanceCoraFloat, Interval.materialise_eq, Zonotope.materialise_eq]
    exact aux_plusError _ _ (Zonotope.mtimesIntervalMatStored_outer _ _ hM ha)
      (Interval.sub_mem_residual hNmem)
  · -- the errors of both sides of `x' = A x + w + δ`
    have hab : M *ᵥ a + M *ᵥ b = M *ᵥ x - M *ᵥ toRealVec s.x := by
      rw [hx, Matrix.mulVec_add, Matrix.mulVec_add]
      abel
    have hMv : ∀ z, M *ᵥ z = toRealMat A *ᵥ z - toRealMat L *ᵥ (toRealMat C *ᵥ z) := fun z => by
      rw [hMdef, Matrix.sub_mulVec, Matrix.mulVec_mulVec]
    rw [hMv x, hMv (toRealVec s.x)] at hab
    have hN' : N = toRealMat A *ᵥ toRealVec s.x + (x' - (toRealMat A *ᵥ x + w)) +
        (toRealMat L *ᵥ (toRealMat C *ᵥ x) + toRealMat L *ᵥ v -
          toRealMat L *ᵥ (toRealMat C *ᵥ toRealVec s.x)) := by
      rw [hN, Matrix.mulVec_sub, Matrix.mulVec_add]
    have : M *ᵥ a = toRealMat A *ᵥ x - toRealMat L *ᵥ (toRealMat C *ᵥ x) -
        (toRealMat A *ᵥ toRealVec s.x - toRealMat L *ᵥ (toRealMat C *ᵥ toRealVec s.x)) -
          M *ᵥ b := by
      rw [← hab]
      abel
    rw [this, hN']
    abel

/-- Every state of the observer: its error set is `D` mapped `k` times, the true state is `x̂` plus
a point of `E₀` plus one point of each earlier error set, and the sums hold every such sum. -/
private theorem aux_states (A : Mat 𝕋 n n) (C : Mat 𝕋 p n) (L : Mat 𝕋 n p)
    (X₀ W : Zonotope (Vec 𝕋 n)) (V : Zonotope (Vec 𝕋 p))
    (yd : List (Interval (Vec 𝕋 p) × Interval (Vec 𝕋 n))) (x w : ℕ → Vec ℝ n) (v : ℕ → Vec ℝ p)
    (h0 : x 0 ∈ X₀.toSet) (hw : ∀ k, w k ∈ W.toSet) (hv : ∀ k, v k ∈ V.toSet)
    (hyd : ∀ k Y δ, yd[k]? = some (Y, δ) → toRealMat C *ᵥ x k + v k ∈ Y.toSet ∧
      x (k + 1) - (toRealMat A *ᵥ x k + w k) ∈ δ.toSet) : -- --- CONCL ---
    let M := (LinearSysDT.errMatFloat A L C).materialiseMat
    let s₀ := step_startCoraFloat L X₀ W V
    let E : ℕ → Set (Vec ℝ n) := fun j => ((Zonotope.mtimesIntervalMatStored M)^[j] s₀.D).toSet
    ∀ k s, (yd.scanl (fun s yd => step_advanceCoraFloat A C M L yd.1 yd.2 s) s₀)[k]? = some s →
      s.D = (Zonotope.mtimesIntervalMatStored M)^[k] s₀.D ∧
      (∃ a ∈ s.E₀.toSet, ∃ b : ℕ → Vec ℝ n, (∀ j < k, b j ∈ E j) ∧
        x k = toRealVec s.x + a + ∑ j ∈ Finset.range k, b j) ∧
      ∀ b : ℕ → Vec ℝ n, (∀ j < k, b j ∈ E j) → ∃ c ∈ s.c.toSet,
        ∀ i, |(∑ j ∈ Finset.range k, b j) i - c i| ≤ toReal (s.r i) := by -- --- PROOF ---
  intro M s₀ E k
  have hM : toRealMat A - toRealMat L * toRealMat C ∈ M.toSet := by
    simp only [M, Interval.materialiseMat_eq]
    exact LinearSysDT.errMatFloat_mem A L C
  induction k with
  | zero =>
    intro s hs
    obtain rfl : s₀ = s := by simpa using hs
    refine ⟨rfl, ⟨x 0 - toRealVec X₀.c, ?_, fun _ => 0, by simp, ?_⟩, fun b _ => ⟨0, ?_, ?_⟩⟩
    · -- a point of `X₀` less its center
      obtain ⟨_, ⟨β, hβ, rfl⟩, e, he, hx⟩ := h0
      refine ⟨_, ⟨β, hβ, rfl⟩, e, he, ?_⟩
      rw [← hx]
      have hz : toRealVec (fun _ : Fin n => (zero : 𝕋)) = 0 := funext fun _ => toReal_zero
      show (toRealVec (fun _ => (zero : 𝕋)) + ∑ l : Fin X₀.h, β l • toRealVec (X₀.G l)) + e =
        (toRealVec X₀.c + ∑ l : Fin X₀.h, β l • toRealVec (X₀.G l)) + e - toRealVec X₀.c
      rw [hz]
      abel
    · show x 0 = toRealVec X₀.c + (x 0 - toRealVec X₀.c) + _
      simp
    · show (0 : Vec ℝ n) ∈ (Interval.origin n : Interval (Vec 𝕋 n)).toSet
      rw [Interval.origin_exact]
      exact Set.mem_singleton _
    · intro i
      show _ ≤ toReal (zero : 𝕋)
      simp [toReal_zero]
  | succ k ih =>
    intro s' hs'
    -- the state before, and the data of the step
    obtain ⟨s, Yδ, hs, hYδ, rfl⟩ : ∃ s Yδ,
        (yd.scanl (fun s yd => step_advanceCoraFloat A C M L yd.1 yd.2 s) s₀)[k]? = some s ∧
        yd[k]? = some Yδ ∧ step_advanceCoraFloat A C M L Yδ.1 Yδ.2 s = s' := by
      rw [List.getElem?_succ_scanl] at hs'
      simpa [Option.bind_eq_some_iff, Option.map_eq_some_iff] using hs'
    obtain ⟨hD, ⟨a, ha, b, hb, hx⟩, hsum⟩ := ih s hs
    obtain ⟨hY, hδ⟩ := hyd k Yδ.1 Yδ.2 hYδ
    refine ⟨?_, ?_, fun b' hb' => ?_⟩
    · simp only [step_advanceCoraFloat, Zonotope.materialise_eq, Function.iterate_succ_apply', hD]
    · obtain ⟨a', ha', hx'⟩ := aux_advance A C L Yδ.1 Yδ.2 s ha hx hδ hY
      refine ⟨a', ha', fun j => Nat.casesOn j (w k - toRealMat L *ᵥ v k)
        fun j => (toRealMat A - toRealMat L * toRealMat C) *ᵥ b j, ?_, ?_⟩
      · rintro (_ | j) hj
        · -- the new error `w - L v`
          have hneg : toRealMat (-L) = -toRealMat L := toRealMat_neg _
          have := Zonotope.plus_outer W (Zonotope.mtimes (-L) V)
            ⟨_, hw k, _, Zonotope.mtimes_outer (-L) V ⟨v k, hv k, rfl⟩, rfl⟩
          simpa [E, s₀, step_startCoraFloat, hneg, Matrix.neg_mulVec, ← sub_eq_add_neg] using this
        · simp only [E, Function.iterate_succ_apply']
          exact Zonotope.mtimesIntervalMatStored_outer _ _ hM (hb j (by omega))
      · rw [Finset.sum_range_succ', hx', Matrix.mulVec_sum]
        rfl
    · -- the box of `D` joins the sums
      obtain ⟨c, hc, hbc⟩ := hsum b' fun j hj => hb' j (by omega)
      have hk : b' k ∈ s.D.toSet := by
        rw [hD]
        exact hb' k (by omega)
      refine ⟨c + toRealVec s.D.c, ?_, fun i => ?_⟩
      · simp only [step_advanceCoraFloat, Interval.materialise_eq]
        exact Interval.plus_outer _ _ (Set.add_mem_add hc (Interval.mem_point s.D.c))
      · have h1 := aux_boxRadius s.D hk i
        have h2 : (∑ j ∈ Finset.range (k + 1), b' j) i - (c + toRealVec s.D.c) i =
            ((∑ j ∈ Finset.range k, b' j) i - c i) + (b' k i - toReal (s.D.c i)) := by
          rw [Finset.sum_range_succ]
          simp only [Pi.add_apply, toRealVec]
          ring
        rw [h2]
        refine (abs_add_le _ _).trans ((add_le_add (hbc i) h1).trans ?_)
        simp only [step_advanceCoraFloat, step_storeCoraFloat, Vector.getElem_ofFn]
        exact add_le_addUp _ _

end LinearSysDT


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearSysDT.observeIntervalCoraFloat_outer (A : Mat 𝕋 n n) (C : Mat 𝕋 p n) (L : Mat 𝕋 n p)
    (X₀ W : Zonotope (Vec 𝕋 n)) (V : Zonotope (Vec 𝕋 p)) (y : List (Interval (Vec 𝕋 p)))
    (d : List (Interval (Vec 𝕋 n))) (x w : ℕ → Vec ℝ n) (v : ℕ → Vec ℝ p) (h0 : x 0 ∈ X₀.toSet)
    (hw : ∀ k, w k ∈ W.toSet) (hv : ∀ k, v k ∈ V.toSet)
    (hstep : ∀ k δ, d[k]? = some δ → x (k + 1) - (toRealMat A *ᵥ x k + w k) ∈ δ.toSet)
    (hy : ∀ k Y, y[k]? = some Y → toRealMat C *ᵥ x k + v k ∈ Y.toSet) (k : ℕ)
    (R : Interval (Vec 𝕋 n))
    (hR : (LinearSysDT.observeIntervalCoraFloat A C L X₀ W V y d)[k]? = some R) : -- --- CONCL ---
    x k ∈ R.toSet := by -- --- PROOF ---
  simp only [LinearSysDT.observeIntervalCoraFloat, List.getElem?_map, Option.map_eq_some_iff] at hR
  obtain ⟨s, hs, rfl⟩ := hR
  obtain ⟨-, ⟨a, ha, b, hb, hx⟩, hsum⟩ := LinearSysDT.aux_states A C L X₀ W V (y.zip d) x w v h0 hw
    hv (fun k Y δ h => by
      obtain ⟨hY, hδ⟩ := List.getElem?_zip_eq_some.mp h
      exact ⟨hy k Y hY, hstep k δ hδ⟩) k s hs
  obtain ⟨c, hc, hbc⟩ := hsum b hb
  rw [hx]
  exact LinearSysDT.aux_estimate ha hc hbc

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
