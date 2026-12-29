module

public import CORALean.Global.LinProg.Certify.Operations.EqualCertified
public import CORALean.Global.LinProg.Certify.Theorems.ContainedCertifiedSubset

@[expose] public section

/-!
# Two polytopes proved equal are

Without a tolerance the answer `true` is the equality of the two sets of real points, whatever the
solver returned.

## Inputs
* `tol` – the tolerance
* `P` – the rows of the first polytope
* `S` – the rows of the second polytope

## Hypotheses
* `tol_nonpos` – the tolerance is not positive
* `hP` – `P` has an offset per inequality
* `hPe` – `P` has an offset per equality
* `hS` – `S` has an offset per inequality
* `hSe` – `S` has an offset per equality
* `h` – the answer is `true`

## Conclusion
* the two have the same points
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]

namespace LinProg


-- =======================================  MAIN THEOREM  ======================================= --

theorem equalCertified_exact {tol : 𝕋} {P S : HalfspaceRows 𝕋}
    (tol_nonpos : toReal tol ≤ 0)
    (hP : P.b.size = P.A.size) (hPe : P.be.size = P.Ae.size)
    (hS : S.b.size = S.A.size) (hSe : S.be.size = S.Ae.size)
    (h : equalCertified tol P S = true) : -- --- CONCL ---
    P.n = S.n ∧ P.toSet P.n = S.toSet P.n := by -- --- PROOF ---
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hn, hsub⟩ := containedCertified_subset tol_nonpos hP hPe hS hSe h1
  refine ⟨hn, Set.Subset.antisymm (containedCertified_subset tol_nonpos hS hSe hP hPe h2).2 ?_⟩
  rwa [← hn] at hsub

end LinProg

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
