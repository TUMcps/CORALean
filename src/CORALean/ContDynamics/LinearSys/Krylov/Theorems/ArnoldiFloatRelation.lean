module

public import CORALean.ContDynamics.LinearSys.Krylov.Theorems.ArnoldiFloatHessenberg
public import CORALean.ContDynamics.LinearSys.Krylov.Theorems.ResidualNormFloatBound
public import CORALean.ContDynamics.LinearSys.Krylov.Theorems.StartErrorFloatBound

@[expose] public section

/-!
# What the float Arnoldi iteration's output means, at every sound dtype

`krylov.arnoldi` returns `ν = normUp c` and `Krylov.arnoldiFloat`'s basis and Hessenberg entries,
rounded as they come: no exact Arnoldi output exists to enclose. What holds of them, and what the
order test (`Krylov.subspaceFloat_error_le`) uses, is the Krylov identity up to computed bounds:
`ν ≥ ‖c‖₂`, the stored `H` is Hessenberg, `‖c - ν v(1)‖₂` is at most `Krylov.startErrorFloat` and
the residual of column `j`, `‖A v(j) - Σ_{i ≤ j+1} h_{i,j} v(i)‖₂`, at most
`Krylov.residualNormFloat`.

## Inputs
* `p` – Newton steps per norm
* `ε` – breakdown threshold
* `A` – matrix
* `c` – start vector
* `k` – passes

## Hypotheses
* none

## Conclusion
* the norm bound, the Hessenberg shape, the start error and every column residual are bounded
-/

-- Authors:       Claude Opus 5.5
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic Matrix

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

/-- `krylov.arnoldi`'s output satisfies the Krylov identity up to the computed bounds. -/
theorem Krylov.arnoldiFloat_relation (p : ℕ) (ε : 𝕋) (A : Mat 𝕋 n n) (c : Vec 𝕋 n)
    (k : ℕ) : -- --- CONCL ---
    let ν := normUp p c
    let st := Krylov.arnoldiFloat p ε A c ν k
    ‖fun r => toReal (c r)‖₂ ≤ toReal ν ∧
      (∀ i j, j + 1 < i → toReal (st.2 i j) = 0) ∧
      ‖fun r => toReal (c r) - toReal ν * toReal (st.1 0)[r]‖₂ ≤
        toReal (Krylov.startErrorFloat p c ν (st.1 0)) ∧
      ∀ j, ‖fun r => (toRealMat A *ᵥ fun l => toReal (st.1 j)[l]) r -
          ∑ i : Fin (j + 2), toReal (st.2 i j) * toReal (st.1 i)[r]‖₂ ≤
        toReal (Krylov.residualNormFloat p A st.1 st.2 j) := by -- --- PROOF ---
  intro ν st
  refine ⟨norm₂_le_normUp p fun _ => le_rfl,
    Krylov.arnoldiFloat_hessenberg p ε A c ν k,
    Krylov.startError_le_startErrorFloat p c ν (st.1 0),
    fun j => Krylov.residual_le_residualNormFloat p A st.1 st.2 j⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
