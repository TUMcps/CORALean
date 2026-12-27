module

public import CORALean.ContDynamics.LinearSysDT.Operations.ObserveDataCoraFloat
public import CORALean.ContSet.Interval.Float.Theorems.Basic
public import CORALean.ContSet.Interval.Float.Theorems.MemPoint
public import CORALean.ContSet.Interval.Float.Theorems.MinusOuter
public import CORALean.ContSet.Interval.Float.Theorems.MtimesIntervalMatOuter
public import CORALean.ContSet.Interval.Float.Theorems.OriginExact
public import CORALean.ContSet.Interval.Float.Theorems.PlusOuter

@[expose] public section

/-!
# The data of the set-based observers holds the exact data

`LinearSysDT.observeDataCoraFloat` returns a box per measurement and per step: the first holds the
measurement `y(k)` without `D u(k)` and `k`, the second the known part `B u(k) + c` of the step. A
matrix, an input or an offset that is absent counts as `0`.

## Inputs
* `B` – the input matrix, if any
* `c` – the state offset, if any
* `D` – the feedthrough matrix, if any
* `k` – the output offset, if any
* `u` – the inputs
* `y` – the measurements

## Hypotheses
* none

## Conclusion
* every box of the measurements and of the steps holds the exact vector
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Matrix CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m p : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A product of a stored matrix and a stored vector lies in the interval product. -/
private theorem LinearSysDT.aux_mulVec_mem (M : Mat 𝕋 n m) (v : Vec 𝕋 m) :
    toRealMat M *ᵥ toRealVec v ∈
      (Interval.mtimesIntervalMat (Interval.point M) (Interval.point v)).toSet :=
  Interval.mtimesIntervalMat_outer _ _
    (Set.mem_iUnion₂.mpr ⟨_, Interval.mem_point M, _, Interval.mem_point v, rfl⟩)


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearSysDT.observeDataCoraFloat_mem (B : Option (Mat 𝕋 n m)) (c : Option (Vec 𝕋 n))
    (D : Option (Mat 𝕋 p m)) (k : Option (Vec 𝕋 p)) (u : List (Vec 𝕋 m))
    (y : List (Vec 𝕋 p)) : -- --- CONCL ---
    let data := LinearSysDT.observeDataCoraFloat B c D k u y
    (∀ (i : ℕ) (yi : Vec 𝕋 p) (Y : Interval (Vec 𝕋 p)), y[i]? = some yi → data.1[i]? = some Y →
      toRealVec yi
        - (match u[i]?, D with | some u, some D => toRealMat D *ᵥ toRealVec u | _, _ => 0)
        - (match k with | some k => toRealVec k | none => 0) ∈ Y.toSet) ∧
    ∀ (i : ℕ) (δ : Interval (Vec 𝕋 n)), data.2[i]? = some δ →
      (match u[i]?, B with | some u, some B => toRealMat B *ᵥ toRealVec u | _, _ => 0)
        + (match c with | some c => toRealVec c | none => 0) ∈ δ.toSet := by -- --- PROOF ---
  have h0 : (0 : Vec ℝ n) ∈ (Interval.origin n : Interval (Vec 𝕋 n)).toSet := by
    rw [Interval.origin_exact]
    exact Set.mem_singleton _
  constructor
  · -- the measurement, minus `D u`, minus `k`
    intro i yi Y hyi hY
    simp only [LinearSysDT.observeDataCoraFloat, List.getElem?_mapIdx, hyi, Option.map_some,
      Option.some.injEq, Interval.materialise_eq] at hY
    subst hY
    unfold LinearSysDT.step_measurementCoraFloat
    -- without `D u`, then without `k`
    have h1 : toRealVec yi -
        (match u[i]?, D with | some u, some D => toRealMat D *ᵥ toRealVec u | _, _ => 0) ∈
        (match u[i]?, D with
          | some u, some D => (Interval.point yi).minus
              (Interval.mtimesIntervalMat (Interval.point D) (Interval.point u))
          | _, _ => Interval.point yi).toSet := by
      split
      · exact Interval.minus_outer _ _
          (Set.sub_mem_sub (Interval.mem_point yi) (LinearSysDT.aux_mulVec_mem _ _))
      · rw [sub_zero]
        exact Interval.mem_point yi
    cases k with
    | none =>
      show _ - 0 ∈ _
      rw [sub_zero]
      exact h1
    | some k => exact Interval.minus_outer _ _ (Set.sub_mem_sub h1 (Interval.mem_point k))
  · -- zero, plus `B u`, plus `c`
    intro i δ hδ
    simp only [LinearSysDT.observeDataCoraFloat, List.getElem?_map, Option.map_eq_some_iff,
      Interval.materialise_eq] at hδ
    obtain ⟨j, hj, rfl⟩ := hδ
    obtain ⟨-, rfl⟩ : i < y.length - 1 ∧ i = j := by
      simpa [List.getElem?_range, List.getElem?_eq_some_iff] using hj
    unfold LinearSysDT.step_driftCoraFloat
    -- with `B u`, then with `c`
    have h1 : (match u[i]?, B with | some u, some B => toRealMat B *ᵥ toRealVec u | _, _ => 0) ∈
        (match u[i]?, B with
          | some u, some B => (Interval.origin n).plus
              (Interval.mtimesIntervalMat (Interval.point B) (Interval.point u))
          | _, _ => Interval.origin n).toSet := by
      split
      · rw [← zero_add (_ *ᵥ _)]
        exact Interval.plus_outer _ _ (Set.add_mem_add h0 (LinearSysDT.aux_mulVec_mem _ _))
      · exact h0
    cases c with
    | none =>
      show _ + 0 ∈ _
      rw [add_zero]
      exact h1
    | some c => exact Interval.plus_outer _ _ (Set.add_mem_add h1 (Interval.mem_point c))

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
