module

public import CORALean.ContDynamics.LinParamSys.Operations.InputSeriesVaryingFloat
public import CORALean.ContSet.Zonotope.Float.Theorems.MatMulOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.MatSmulOuter
public import CORALean.ContSet.Interval.Float.Theorems.MatMulOuter
public import CORALean.ContDynamics.LinParamSys.Theorems.MemInputSeriesFloat
public import CORALean.ContDynamics.LinParamSys.Theorems.MemTieFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.NormUpperBoundFloat
public import CORALean.ContDynamics.LinearSys.Theorems.ExponentialRemainderFloatSubset
public import CORALean.ContSet.Interval.Float.Theorems.SmulOuter
public import CORALean.ContSet.Interval.Real.Theorems.NormLeAbsMax

@[expose] public section

/-!
# The computed input solution holds every run at time-varying parameters

A product of `j` values of `r A(·)` lies in the `j`-th computed power: the zonotope powers by the
set product's enclosure, the interval powers by the interval product's. `mem_inputSeriesFloat` and
`mem_tieFloat` then apply at the signal `A(·)`.

## Inputs
* `B` – input matrix, if any
* `c` – constant offset
* `U` – centered input set
* `uTrans` – constant input
* `M` – matrix zonotope
* `r` – step
* `k` – intermediate order
* `η` – Taylor order
* `order` – zonotope order
* `A` – matrix signal
* `u` – input signal
* `x` – run from the origin
* `y` – homogeneous run

## Hypotheses
* `hr` – step positive
* `hA` – matrix in the zonotope at every time
* `hAi` – matrix entries integrable
* `hu` – input integrable
* `hU0` – origin in the input set
* `huU` – input values in the shifted set
* `hxc` – run continuous
* `hx` – run from the origin
* `hyc` – homogeneous run continuous
* `hy` – homogeneous run

## Conclusion
* the run in the computed sets, the homogeneous run as chord plus correction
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
/-- A product of `j + 1` values of `r A(·)` lies in the `j`-th matrix-zonotope power. -/
private theorem aux_zono_mem {M : Zonotope (Mat 𝕋 n n)} {r : 𝕋} {A : ℝ → Mat ℝ n n}
    (hA : ∀ s, A s ∈ M.toSet) : -- --- CONCL ---
    ∀ (j : ℕ) (s : List ℝ), s.length = j + 1 → (s.map fun σ => toReal r • A σ).prod ∈
      ((fun P => (Zonotope.matMul P (Zonotope.matSmul r r M).materialiseMat).materialiseMat)^[j]
        (Zonotope.matSmul r r M).materialiseMat).toSet := by -- --- PROOF ---
  -- one factor: the scaled zonotope holds it
  have h1 : ∀ σ, toReal r • A σ ∈ (Zonotope.matSmul r r M).materialiseMat.toSet := fun σ => by
    rw [Zonotope.materialiseMat_eq]
    exact Zonotope.matSmul_outer le_rfl le_rfl M (hA σ)
  intro j
  induction j with
  | zero =>
    intro s hs
    obtain ⟨σ, rfl⟩ := List.length_eq_one_iff.mp hs
    simpa using h1 σ
  -- the last factor comes off on the right
  | succ j ih =>
    intro s hs
    rcases List.eq_nil_or_concat s with rfl | ⟨t, σ, rfl⟩
    · simp at hs
    have ht : t.length = j + 1 := by simpa using hs
    rw [Function.iterate_succ_apply', Zonotope.materialiseMat_eq]
    refine Zonotope.matMul_outer _ _ ?_
    simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
    exact ⟨_, ih t ht, _, h1 σ, by simp⟩

omit [ToRat 𝕋] in
/-- A product of `k + j + 1` values of `r A(·)` lies in the `j`-th interval power. -/
private theorem aux_int_mem {M : Zonotope (Mat 𝕋 n n)} {r : 𝕋} {A : ℝ → Mat ℝ n n}
    (hA : ∀ s, A s ∈ M.toSet) {k : ℕ} (hk : 1 ≤ k) : -- --- CONCL ---
    let rA := (Zonotope.matSmul r r M).materialiseMat
    let box := rA.matInterval.materialiseMat
    let last := (fun P => (Zonotope.matMul P rA).materialiseMat)^[k - 1] rA
    ∀ (j : ℕ) (s : List ℝ), s.length = k + j + 1 → (s.map fun σ => toReal r • A σ).prod ∈
      ((fun I => (Interval.matMul I box).materialiseMat)^[j] (Interval.matMul box
        last.matInterval.materialiseMat).materialiseMat).toSet := by -- --- PROOF ---
  intro rA box last
  -- one factor in the box of `r A`
  have h1 : ∀ σ, toReal r • A σ ∈ box.toSet := fun σ => by
    simp only [box, rA, Interval.materialiseMat_eq, Zonotope.materialiseMat_eq]
    exact Zonotope.matInterval_contains _ (Zonotope.matSmul_outer le_rfl le_rfl M (hA σ))
  intro j
  induction j with
  | zero =>
    intro s hs
    rcases s with _ | ⟨σ, t⟩
    · simp at hs
    have ht : t.length = (k - 1) + 1 := by
      simp only [List.length_cons] at hs
      omega
    rw [Function.iterate_zero_apply, Interval.materialiseMat_eq, List.map_cons, List.prod_cons]
    refine Interval.matMul_outer _ _ (h1 σ) ?_
    rw [Interval.materialiseMat_eq]
    exact Zonotope.matInterval_contains _ (aux_zono_mem hA (k - 1) t ht)
  -- one more factor, on the right
  | succ j ih =>
    intro s hs
    rcases List.eq_nil_or_concat s with rfl | ⟨t, σ, rfl⟩
    · simp at hs
    have ht : t.length = k + j + 1 := by
      simp only [List.concat_eq_append, List.length_append, List.length_singleton] at hs
      omega
    rw [Function.iterate_succ_apply', Interval.materialiseMat_eq]
    have h := Interval.matMul_outer _ box (ih t ht) (h1 σ)
    simpa using h


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinParamSys.mem_inputSeriesVaryingFloat {B : Option (Mat 𝕋 n m)} {c : Vec 𝕋 n}
    {U : Zonotope (Vec 𝕋 m)} {uTrans : Vec 𝕋 m} {M : Zonotope (Mat 𝕋 n n)} {r : 𝕋}
    {k η order : ℕ} (hr : 0 < toReal r) {A : ℝ → Mat ℝ n n} (hA : ∀ s, A s ∈ M.toSet)
    (hAi : ∀ i j a b, IntervalIntegrable (fun s => A s i j) volume a b)
    {u : ℝ → Vec ℝ m} (hu : ∀ a b, IntervalIntegrable u volume a b)
    (hU0 : (0 : Vec ℝ m) ∈ U.toSet)
    (huU : ∀ s ∈ Set.Icc 0 (toReal r), u s - (fun j => toReal (uTrans j)) ∈ U.toSet)
    {x : ℝ → Vec ℝ n} (hxc : ContinuousOn x (Set.Icc 0 (toReal r)))
    (hx : ∀ s ∈ Set.Icc 0 (toReal r), x s = ∫ σ in (0:ℝ)..s,
      (A σ *ᵥ x σ + ((B.elim 0 toRealMat) *ᵥ u σ + fun i => toReal (c i))))
    {y : ℝ → Vec ℝ n} (hyc : ContinuousOn y (Set.Icc 0 (toReal r)))
    (hy : ∀ s ∈ Set.Icc 0 (toReal r), y s = y 0 + ∫ σ in (0:ℝ)..s, A σ *ᵥ y σ) : -- --- CONCL ---
    ∀ res ∈ LinParamSys.inputSeriesVaryingFloat B c U uTrans M r k η order,
      (∀ t ∈ Set.Icc 0 (toReal r), ∃ τ ∈ res.1.trans.toSet, ∃ κ ∈ res.1.correction.toSet,
        ∃ τ' ∈ res.1.trans.toSet, ∃ z ∈ res.1.input.toSet,
          x t = (t / toReal r) • τ + κ + (z - τ')) ∧
      x (toReal r) ∈ res.1.input.toSet ∧
      ∀ t ∈ Set.Icc 0 (toReal r), ∃ N : ℕ → Mat ℝ n n, ∃ F ∈ res.2.toSet,
        y t = y 0 + (t / toReal r) • (∑ k ∈ Finset.range η,
            ((Nat.factorial (k + 1) : ℝ))⁻¹ • (N (k + 1) *ᵥ y 0))
          + F *ᵥ y 0 := by -- --- PROOF ---
  intro res hres
  unfold LinParamSys.inputSeriesVaryingFloat at hres
  split_ifs at hres with h1
  swap
  · cases hres
  simp only [Option.mem_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hres
  obtain ⟨rem, hrem, res', hres', rfl⟩ := hres
  set P := LinParamSys.step_varyingZonoPowers M r k with hP
  set Q := LinParamSys.step_varyingIntPowers M r k η with hQ
  have hlen : P.length = k := by
    rw [hP, LinParamSys.step_varyingZonoPowers, List.length_iterate]
  have hlenQ : Q.length = η - k := by
    rw [hQ, LinParamSys.step_varyingIntPowers, List.length_iterate]
  have hη : P.length + Q.length = η := by omega
  -- 1. the powers hold the products of the values of the matrix
  have hZ : ∀ (j : ℕ) (hj : j < P.length) (s : List ℝ), s.length = j + 1 →
      (s.map fun σ => toReal r • A σ).prod ∈ P[j].toSet := fun j hj s hs => by
    simp only [hP, LinParamSys.step_varyingZonoPowers, List.getElem_iterate]
    exact aux_zono_mem hA j s hs
  have hI : ∀ (j : ℕ) (hj : j < Q.length) (s : List ℝ), s.length = P.length + j + 1 →
      (s.map fun σ => toReal r • A σ).prod ∈ Q[j].toSet := fun j hj s hs => by
    simp only [hQ, LinParamSys.step_varyingIntPowers, List.getElem_iterate]
    exact aux_int_mem hA h1.1 j s (by omega)
  -- 2. the box of `r A`, its remainder and the norm bound
  set X := (Interval.smul r r M.matInterval).materialiseMat with hX
  have hXmem : ∀ s, toReal r • A s ∈ X.toSet := fun s => by
    rw [hX, Interval.materialiseMat_eq]
    exact Interval.smul_outer le_rfl le_rfl _ (Zonotope.matInterval_contains _ (hA s))
  have hXrem : ∃ Y : CORALean.Real.Interval (Mat ℝ n n), (∀ s, toReal r • A s ∈ Y.toSet)
      ∧ (CORALean.Real.MatExp.exponentialRemainder Y (P.length + Q.length)).toSet
        ⊆ rem.toSet :=
    ⟨X.nominal, hXmem, by
      rw [hη]
      exact MatExp.exponentialRemainder_subset X η rem hrem⟩
  have hnorm : ∀ s, ‖A s‖ ≤ toReal (MatExp.normUpperBound M.matInterval) := fun s =>
    (CORALean.Real.Interval.norm_le_absMax (Zonotope.matInterval_contains _ (hA s))).trans
      (MatExp.norm_absMax_le_normUpperBound _)
  -- the two general theorems at the signal
  have h := LinParamSys.mem_inputSeriesFloat hr hAi hnorm hZ hI (by omega) hXrem hu hU0 huU hxc hx
    res' hres'
  refine ⟨h.1, h.2, fun t ht => ?_⟩
  obtain ⟨N, -, -, F, hF, he⟩ := LinParamSys.mem_tieFloat hr hAi hZ hI hXrem hyc hy t ht
  rw [hη] at he
  exact ⟨N, F, hF, he⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
