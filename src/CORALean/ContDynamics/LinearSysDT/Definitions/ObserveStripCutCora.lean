module

public import CORALean.Global.Interfaces

@[expose] public section

/-!
# The cuts of CORA.cpp's strip-based observers

How CORA.cpp's strip-based observers (`priv_observe_strip`) cut a zonotope by the strips of a
measurement: one by one at the gain of FRad-A, which each strip computes from the zonotope it cuts
[1, Eq. 38]; one by one at the columns of the gain of step `k` (PRad-A); all at once at the gain of
step `k` (PRad-B to PRad-D, FRad-B); or one by one by the candidate of [2] along a generator
(VolMin-B), `choice k i` the generator of strip `i` in step `k`, none for the zonotope itself. The
gains of FRad-B (a matrix inverse) and the choices of VolMin-B (a singular value decomposition) are
what CORA.cpp computes outside the arithmetic the observer is certified for.

## References

* [1] [A. Alanwar, J. J. Rath, H. Said, K. H. Johansson and M. Althoff. "Distributed Set-Based
      Observers Using Diffusion Strategies". Journal of the Franklin Institute,
      2023.](../../../../../references/2023/alanwar-jfi-diffusion-observers.md)
* [2] [J. M. Bravo, T. Alamo and E. F. Camacho. "Bounded error identification of systems with
      time-varying parameters". IEEE Transactions on Automatic Control,
      2006.](../../../../../references/2006/bravo-tac-bounded-error-identification.md)
-/

-- Authors:       Claude Opus 5.5
-- Written:       17-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- ========================================  MAIN TYPE  ========================================= --

/-- The cut of each step of CORA.cpp's strip-based observers, at the scalar `𝕋`, the state
dimension `n` and the number `p` of strips. -/
inductive LinearSysDT.ObserveStripCutCora (𝕋 : Type) (n p : ℕ) where
  | alamoFRad
  | columns (L : ℕ → Mat 𝕋 n p)
  | gain (L : ℕ → Mat 𝕋 n p)
  | bravo (choice : ℕ → Fin p → Option ℕ)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
