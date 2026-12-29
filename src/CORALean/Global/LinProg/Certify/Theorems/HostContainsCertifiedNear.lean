module

public import CORALean.Global.LinProg.Certify.Operations.HostContainsCertified
public import CORALean.Global.LinProg.Certify.Theorems.MemberCertifiedSound

@[expose] public section

/-!
# A point that CORA.cpp finds in a constrained zonotope is near it

At any tolerance: the set has a point that differs from `p` in no coordinate by more than the
tolerance, or that share of the coordinate's size.

## Inputs
* `tol` – the tolerance
* `Z` – the set
* `p` – the point

## Hypotheses
* `tol_nonneg` – the tolerance is not negative
* `h` – the answer is `true`

## Conclusion
* a point of the set that near to `p`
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

theorem HostConZonotope.containsCertified_near {tol : 𝕋} {Z : HostConZonotope 𝕋} {p : Array 𝕋}
    (tol_nonneg : 0 ≤ toReal tol) (h : Z.containsCertified tol p = true) : -- --- CONCL ---
    ∃ q ∈ Z.exact.toSet, ∀ i : Fin Z.n, |q i - toReal (p.getD i zero)| ≤
      toReal tol * max 1 |toReal (p.getD i zero)| := by -- --- PROOF ---
  obtain ⟨x, -, hx⟩ := (Option.any_eq_true _ _).mp h
  obtain ⟨q, hq, hd⟩ := ExactConZonotope.memberCertified_sound hx
  refine ⟨q, hq, fun i => ?_⟩
  have hi : (i : ℕ) < Z.n := i.isLt
  have := hd i
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map, List.getElem?_toArray,
    List.getElem?_range hi, Option.map_some, Option.getD_some, step_reach] at this
  push_cast at this
  rw [ToRat.toReal_toRat, ToRat.toReal_toRat] at this
  -- the share is at most the tolerance
  simp only [Array.getD_eq_getD_getElem?]
  refine this.trans (max_le ?_ ?_)
  · exact le_mul_of_one_le_right tol_nonneg (le_max_left _ _)
  · exact mul_le_mul (min_le_left _ _) (le_max_right _ _) (abs_nonneg _) tol_nonneg

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
