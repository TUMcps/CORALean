module

public import CORALean.Global.LinProg.Certify.Operations.EqualCertified
public import CORALean.Global.LinProg.Certify.Theorems.ContainedCertifiedWithin

@[expose] public section

/-!
# Two polytopes proved equal at a tolerance

At any tolerance the answer `true` says that each polytope lies in the other one with its rows
enlarged by the tolerance (`HalfspaceRows.IsWithin`). A tolerance that is not positive counts as
zero.

## Inputs
* `tol` – the tolerance
* `P` – the rows of the first polytope
* `S` – the rows of the second polytope

## Hypotheses
* `hP` – `P` has an offset per inequality
* `hPe` – `P` has an offset per equality
* `hS` – `S` has an offset per inequality
* `hSe` – `S` has an offset per equality
* `h` – the answer is `true`

## Conclusion
* the two are the same up to the tolerance
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinProg.equalCertified_within {tol : 𝕋} {P S : HalfspaceRows 𝕋}
    (hP : P.b.size = P.A.size) (hPe : P.be.size = P.Ae.size)
    (hS : S.b.size = S.A.size) (hSe : S.be.size = S.Ae.size)
    (h : equalCertified tol P S = true) : -- --- CONCL ---
    P.IsWithin (max (toReal tol) 0) S := by -- --- PROOF ---
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hn, hsub⟩ := containedCertified_within hP hPe hS hSe h1
  refine ⟨hn, (containedCertified_within hS hSe hP hPe h2).2, ?_⟩
  rwa [← hn] at hsub

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
