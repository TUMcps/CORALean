module

public import CORALean.ContDynamics.LinearSysDT.Operations.GeneralOutputFloat
public import CORALean.ContSet.Interval.Float.Theorems.Basic
public import CORALean.ContSet.Interval.Float.Theorems.MatMulOuter
public import CORALean.ContSet.Interval.Float.Theorems.MatPlusOuter
public import CORALean.ContSet.Interval.Float.Theorems.MatPowOuter
public import CORALean.ContSet.Interval.Float.Theorems.MemPoint
public import CORALean.ContSet.Interval.Float.Theorems.MtimesMem
public import CORALean.ContSet.Interval.Float.Theorems.PlusOuter

@[expose] public section

/-!
# The general output model holds the maps of the real system

`A^(k+1)`, `A^(k-j) B`, `C A^k` and `C A^(k-1-j) B` of the stored matrices lie in the interval
matrices of `generalOutputFloat`, `D` on the diagonal and zero beyond it. An outer statement.

## Inputs
* `sys` – system
* `k` – time point
* `j` – time point of the input

## Hypotheses
* none

## Conclusion
* real maps lie in the interval ones
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Matrix CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearSysDT.generalOutputFloat_outer (sys : LinearSysDT 𝕋 n) (k j : ℕ) : -- --- CONCL ---
    let G := sys.generalOutputFloat
    let A := toRealMat sys.A
    let B := toRealMat sys.B
    let C := toRealMat sys.C
    A ^ (k + 1) ∈ (G.A k).toSet ∧ (if j ≤ k then A ^ (k - j) * B else 0) ∈ (G.B k j).toSet ∧
      C * A ^ k ∈ (G.C k).toSet ∧
      (if j = k then toRealMat sys.D else if j < k then C * (A ^ (k - 1 - j) * B) else 0)
        ∈ (G.D k j).toSet := by -- --- PROOF ---
  intro G A B C
  have hpow := Interval.matPow_outer (Interval.point sys.A) (M := A) (Interval.mem_point sys.A)
  -- the blocks `A^i B`
  have hAB : ∀ i, A ^ i * B ∈
      ((Interval.matMul ((Interval.point sys.A).matPow i) (Interval.point sys.B)).materialiseMat
        ).toSet := fun i => by
    rw [Interval.materialiseMat_eq]
    exact Interval.matMul_outer _ _ (hpow i) (Interval.mem_point sys.B)
  have hzero : ∀ {r c : ℕ}, (0 : Mat ℝ r c)
      ∈ (Interval.point fun _ _ => (zero : 𝕋) : Interval (Mat 𝕋 r c)).toSet := fun p => by
    show toReal (zero : 𝕋) ≤ 0 ∧ (0 : ℝ) ≤ toReal (zero : 𝕋)
    rw [toReal_zero]; exact ⟨le_rfl, le_rfl⟩
  refine ⟨hpow _, ?_, Interval.matMul_outer _ _ (Interval.mem_point sys.C) (hpow k), ?_⟩
  · show _ ∈ (if j ≤ k then _ else _ : Interval (Mat 𝕋 n sys.m)).toSet
    split_ifs
    exacts [hAB _, hzero]
  · show _ ∈ (if j = k then _ else if j < k then _ else _ : Interval (Mat 𝕋 sys.q sys.m)).toSet
    split_ifs
    exacts [Interval.mem_point sys.D, Interval.matMul_outer _ _ (Interval.mem_point sys.C) (hAB _),
      hzero]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
