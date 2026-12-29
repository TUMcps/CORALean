module

public import CORALean.ContDynamics.NonlinearSys.Theorems.InnerCutFloatMem
public import CORALean.ContDynamics.NonlinearSys.Theorems.InnerErrorFloatMem
public import CORALean.ContDynamics.NonlinearSys.Theorems.MinkowskiDiffAddSubsetReachSetExact

@[expose] public section

/-!
# A step of the inner reach in floats holds reachable states only

Every state of the polytope that `innerCutFloat` returns for the error of `innerErrorFloat` is the
end of a run that starts in the start polytope under the constant input `u`: [1, Prop. 1] with a
stored matrix `M` for `e^{AΔt}`. The hypotheses of that theorem are what the two operations check,
`innerErrorFloat_mem` (the runs exist and stay near the linearization) and `innerCutFloat_mem` (the
error and the rounding are paid by the offsets). Left to the caller are the boxes of two polytopes,
which linear programs certify.

## Inputs
* `p` – depth of the elementary functions
* `g` – trees of the system
* `sys` – system
* `u` – constant input
* `options` – options of the linear step
* `enlarge` – enlargement of the error
* `fuel` – iteration bound
* `C` – normals of the start polytope
* `d` – offsets of the start polytope
* `X` – box of the start polytope
* `abstrerr` – the last step's abstraction error
* `M` – computed exponential
* `K` – computed inverse of the exponential
* `Y` – box of the polytope before the last correction

## Hypotheses
* `hg` – the trees denote the system
* `hX` – the box holds the start polytope

## Conclusion
* the polytope at the end of the step lies in the exact reachable set

## References

* [1] [M. Wetzlinger, A. Kulmburg and M. Althoff. "Inner Approximations of Reachable Sets for
      Nonlinear Systems using the Minkowski Difference". IEEE Control Systems Letters,
      2024.](../../../../../references/2024/wetzlinger-lcss-inner-minkowski-difference.md)
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic ContSetLike Set Matrix NormedSpace

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m k : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem NonlinearSys.innerStepFloat_subset_reachSetExact {p : ℕ} {g : Fin n → DynExpr 𝕋}
    {sys : NonlinearSys n m} (hg : ∀ z v, sys.f z v = fun i => (g i).eval z v) {u : Vec 𝕋 m}
    {options : LinearSys.ReachFloatOptions 𝕋} {enlarge : 𝕋} {fuel : ℕ} {C : Mat 𝕋 k n}
    {d : Vec 𝕋 k} {X : Interval (Vec 𝕋 n)} {abstrerr : Vec 𝕋 n} {M K : Mat 𝕋 n n}
    {Y : Interval (Vec 𝕋 n)}
    (hX : {x | ∀ i, (toRealMat C *ᵥ x) i ≤ toReal (d i)} ⊆ X.toSet) : -- --- CONCL ---
    ∀ E ∈ NonlinearSys.innerErrorFloat p g u options enlarge fuel X abstrerr,
    ∀ R ∈ NonlinearSys.innerCutFloat E.1 M K options.Δt C d X E.2.1 E.2.2.1.interval Y,
      {y | ∀ i, (toRealMat R.normal *ᵥ y) i ≤ toReal (R.offset₀ i)} ⊆ Y.toSet →
      {y | ∀ i, (toRealMat R.normal *ᵥ y) i ≤ toReal (R.offset i)} ⊆
        sys.reachSetExact (S := ExactSet) (Icc 0 (toReal options.Δt))
          {x | ∀ i, (toRealMat C *ᵥ x) i ≤ toReal (d i)} {toRealVec u}
          (toReal options.Δt) := by -- --- PROOF ---
  intro E hE R hR hY y hy
  obtain ⟨hΔt, ⟨Ω, L, hLip, hex⟩, herr⟩ := NonlinearSys.innerErrorFloat_mem hg E hE
  obtain ⟨hdet, hr0, hpre, hbox⟩ := NonlinearSys.innerCutFloat_mem R hR fun y hy => hY hy
  -- the error of the step is in the symmetric box `B`
  set r : Vec ℝ n := toRealVec R.radius with hr
  set B : Set (Vec ℝ n) := Icc (-r) r with hB
  have hBmem : ∀ e : Vec ℝ n, e ∈ B ↔ ∀ j, |e j| ≤ toReal (R.radius j) := fun e =>
    ⟨fun h j => abs_le.mpr ⟨h.1 j, h.2 j⟩, fun h => ⟨fun j => (abs_le.mp (h j)).1,
      fun j => (abs_le.mp (h j)).2⟩⟩
  set v : Vec ℝ n := toRealVec R.center - toRealMat M *ᵥ toRealVec E.2.1 with hv
  have hmap : ∀ x : Vec ℝ n, toRealMat M *ᵥ x + v
      = toRealMat M *ᵥ (x - toRealVec E.2.1) + toRealVec R.center := fun x => by
    rw [hv, Matrix.mulVec_sub]; abel
  have hne : B.Nonempty := ⟨0, (hBmem 0).mpr fun j => by simpa using hr0 j⟩
  -- the difference with `B` is reached
  have h := NonlinearSys.minkowskiDiff_add_subset_reachSetExact (S := ExactSet) sys
    {x | ∀ i, (toRealMat C *ᵥ x) i ≤ toReal (d i)} {toRealVec u} hΔt.le (toRealMat M) hdet v
    (E := B) isCompact_Icc (convex_Icc _ _) hne (c := 0)
    (fun e he => by
      rw [smul_zero, zero_sub]
      exact (hBmem _).mpr fun j => by rw [Pi.neg_apply, abs_neg]; exact (hBmem e).mp he j)
    (mem_singleton _) hLip (fun x₀ hx₀ => hex x₀ (hX hx₀))
    (fun x₀ hx₀ x hx0 hd => (hBmem _).mpr fun j => by
      have h1 := herr x₀ (hX hx₀) x hx0 hd
      have h2 := hbox x₀ (hX hx₀) _ (Zonotope.interval_contains _ h1) j
      rwa [sub_add_cancel, ← hmap] at h2)
  refine h ⟨y, fun e he => ?_, by simp⟩
  obtain ⟨x, hx, hxe⟩ := hpre y hy e ((hBmem e).mp he)
  exact ⟨x, hx, (hmap x).trans hxe⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
