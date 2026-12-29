module

public import CORALean.Global.LinProg.Certify.Operations.ContainedCertified
public import CORALean.Global.LinProg.Certify.Theorems.OfHalfspacesFeasible
public import CORALean.Global.LinProg.Certify.Theorems.RowFollowsSound

@[expose] public section

/-!
# What `true` says of two polytopes at any tolerance

Of the compared rows (of length one at a positive tolerance, `step_compared`), every one of the
outer polytope is a row of the inner one up to the tolerance, or is bounded over the inner one by a
value that is at most its offset or agrees with it up to the tolerance.

## Inputs
* `tol` – the tolerance
* `S` – the rows of the outer polytope
* `P` – the rows of the inner polytope

## Hypotheses
* `h` – the answer is `true`

## Conclusion
* every row of `S` is one of `P` or follows from `P`, up to the tolerance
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

theorem containedCertified_rows {tol : 𝕋} {S P : HalfspaceRows 𝕋}
    (h : containedCertified tol S P = true) : -- --- CONCL ---
    ∃ S' ∈ step_compared tol S, ∃ P' ∈ step_compared tol P,
      ∀ i < S'.equalityToInequalityFloat.1.size,
        let a := S'.equalityToInequalityFloat.1.getD i #[]
        let b := S'.equalityToInequalityFloat.2.getD i zero
        step_hasRow tol P' a b = true ∨ (ofHalfspaces P' #[] #[]).Feasible = ∅ ∨ ∃ v : 𝕋,
          (∀ x ∈ (ofHalfspaces P' #[] #[]).Feasible,
            ∑ j : Fin (ofHalfspaces P' #[] #[]).n, toReal (a.getD j zero) * x j ≤ toReal v) ∧
          (le v b = true ∨
            ltStrict zero tol = true ∧ withinTolMul tol v b = true) := by -- --- PROOF ---
  unfold containedCertified at h
  split at h
  · rename_i S' P' hS hP
    refine ⟨S', hS, P', hP, fun i hi => ?_⟩
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true] at h
    -- the row is one of `P'`, or its certificate bounds it
    exact (h.2 i hi).imp id rowFollows_sound
  · exact absurd h (by simp)

end LinProg

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
