module

public import CORALean.Global.LinProg.Certify.Operations.ContainedCertified
public import CORALean.Global.LinProg.Certify.Theorems.OfHalfspacesFeasible
public import CORALean.Global.LinProg.Certify.Theorems.RowFollowsSound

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
-- Last update:   ---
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
  -- without a positive tolerance
  have htol : ltStrict zero tol = false := by
    by_contra hc
    have := toReal_lt_of_ltStrict (Bool.eq_true_of_not_eq_false hc)
    rw [toReal_zero] at this
    exact absurd tol_nonpos (not_le.mpr this)
  -- the rows are compared as they are
  simp only [containedCertified, step_compared, step_hasRow, htol, Bool.false_eq_true, if_false,
    Bool.false_and, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨hn, hdim⟩, hrow⟩ := h
  refine ⟨hdim, fun x hx => ?_⟩
  -- a point of `P` is one of its program
  have hfeas : x ∈ (ofHalfspaces P #[] #[]).Feasible := by
    refine (ofHalfspaces_feasible P #[] #[] hn x).mpr ⟨fun i => ?_, fun i => ?_, by simp⟩
    · exact hx.1 i (hP ▸ i.isLt)
    · exact hx.2 i (hPe ▸ i.isLt)
  -- so every row of `S` holds, its equalities as two
  rw [← S.equalityToInequalityFloat_exact P.n hS hSe]
  refine ⟨fun i hi => ?_, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  rcases rowFollows_sound (hrow i hi) with he | ⟨v, hv, hle⟩
  · exact absurd hfeas (by rw [he]; exact Set.notMem_empty _)
  · rcases hle with hle | ⟨ht, -⟩
    · exact (hv x hfeas).trans (toReal_le_of_le hle)
    · exact absurd ht (by simp [htol])

end LinProg

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
