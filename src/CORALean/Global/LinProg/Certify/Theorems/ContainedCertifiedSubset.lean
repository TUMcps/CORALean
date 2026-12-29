module

public import CORALean.Global.LinProg.Certify.Theorems.ContainedCertifiedWithin

@[expose] public section

/-!
# A polytope proved to lie in another one does

Without a tolerance the answer `true` is the inclusion of the two sets of real points, whatever the
solver returned.

## Inputs
* `tol` – the tolerance
* `S` – the rows of the outer polytope
* `P` – the rows of the inner polytope

## Hypotheses
* `tol_nonpos` – the tolerance is not positive
* `hS` – `S` has an offset per inequality
* `hSe` – `S` has an offset per equality
* `hP` – `P` has an offset per inequality
* `hPe` – `P` has an offset per equality
* `h` – the answer is `true`

## Conclusion
* the two have as many coordinates and every point of `P` is one of `S`
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   29-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]

namespace LinProg


-- =======================================  MAIN THEOREM  ======================================= --

theorem containedCertified_subset {tol : 𝕋} {S P : HalfspaceRows 𝕋}
    (tol_nonpos : toReal tol ≤ 0)
    (hS : S.b.size = S.A.size) (hSe : S.be.size = S.Ae.size)
    (hP : P.b.size = P.A.size) (hPe : P.be.size = P.Ae.size)
    (h : containedCertified tol S P = true) : -- --- CONCL ---
    S.n = P.n ∧ P.toSet P.n ⊆ S.toSet P.n := by -- --- PROOF ---
  obtain ⟨hn, hsub⟩ := containedCertified_within hS hSe hP hPe h
  refine ⟨hn, fun x hx => ?_⟩
  -- nothing is added without a tolerance
  have := hsub hx
  simp only [HalfspaceRows.enlarged, max_eq_right tol_nonpos, zero_mul, add_zero, abs_nonpos_iff,
    sub_eq_zero] at this
  exact this

end LinProg

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
