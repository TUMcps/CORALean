module

public import CORALean.Global.LinProg.Certify.Operations.HostContainsCertified
public import CORALean.Global.LinProg.Certify.Theorems.MemberCertifiedSound

@[expose] public section

/-!
# A point that CORA.cpp finds in a constrained zonotope is there

Without a tolerance the answer `true` is membership in the exact set of the stored values, whatever
the solver returned.

## Inputs
* `tol` – the tolerance
* `Z` – the set
* `p` – the point

## Hypotheses
* `tol_zero` – there is no tolerance
* `h` – the answer is `true`

## Conclusion
* the point is one of the set
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- =======================================  MAIN THEOREM  ======================================= --

theorem HostConZonotope.containsCertified_sound {tol : 𝕋} {Z : HostConZonotope 𝕋} {p : Array 𝕋}
    (tol_zero : toReal tol = 0) (h : Z.containsCertified tol p = true) : -- --- CONCL ---
    (fun i : Fin Z.n => toReal (p.getD i zero)) ∈ Z.exact.toSet := by -- --- PROOF ---
  obtain ⟨x, -, hx⟩ := (Option.any_eq_true _ _).mp h
  obtain ⟨q, hq, hd⟩ := ExactConZonotope.memberCertified_sound hx
  -- no coordinate may miss the set
  have ht : ToRat.toRat tol = 0 := by
    have := ToRat.toReal_toRat tol
    rw [tol_zero] at this
    exact_mod_cast this
  have heq : q = fun i : Fin Z.n => toReal (p.getD i zero) := by
    funext i
    have hi : (i : ℕ) < Z.n := i.isLt
    have := hd i
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map, List.getElem?_toArray,
      List.getElem?_range hi, Option.map_some, Option.getD_some, step_reach, ht] at this
    norm_num at this
    rw [ToRat.toReal_toRat] at this
    simpa [Array.getD_eq_getD_getElem?, sub_eq_zero] using this
  rwa [← heq]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
