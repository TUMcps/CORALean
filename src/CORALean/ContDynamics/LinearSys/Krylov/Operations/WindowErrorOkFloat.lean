module

public import CORALean.ContDynamics.LinearSys.Krylov.Operations.RestartedErrorOkFloat

@[expose] public section

/-!
# Whether the error bound inside a restart window is certified

The bound of `Krylov.windowErrorBoundFloat` ([1, Sec. 7] inside a window) grows the accumulated
error by `e^{μ⁺Δt_N}`, `μ⁺ = max(0, rate)`. It is certified when `Krylov.restartedErrorOkFloat`
holds for the finished windows, the window's length is nonnegative and `μ⁺Δt_N` is within the
exponential's range; for a stable matrix (`rate ≤ 0`) that is `0`.

## Inputs
* `q` – squarings of the exponential
* `c` – Lyapunov weight
* `Δt` – lengths of the windows, `Δt N` that of the window in question
* `N` – number of finished windows

## Output
* whether the bound is certified

## References

* [1] [T. Jawecki, W. Auzinger and O. Koch. "Computable upper error bounds for Krylov approximations
      to matrix exponentials and associated φ-functions". BIT Numerical Mathematics,
      2020.](../../../../../../references/2020/jawecki-bit-krylov-error-bounds.md)
-/

-- Authors:       Claude Sonnet 5.5
-- Written:       12-November-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `Krylov.restartedErrorOkFloat`, `Δt_N ≥ 0` and `μ⁺Δt_N` within `expUp`'s range. -/
def Krylov.windowErrorOkFloat (q : ℕ) (c : Krylov.LyapunovCertificateFloat 𝕋) (Δt : ℕ → 𝕋)
    (N : ℕ) : Bool :=
  Krylov.restartedErrorOkFloat q c Δt N && le zero (Δt N) &&
    le (mulUp (maximum zero c.rate) (Δt N)) (nsmulDown (2 ^ (q - 1)) one)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
