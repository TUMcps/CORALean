module

public import CORALean.Global.LinProg.Certify.Operations.PointsCertified
public import CORALean.Global.LinProg.Certify.Theorems.MemberCertifiedSound
public import CORALean.Global.LinProg.Certify.Theorems.HostContainsCertifiedNear

@[expose] public section

/-!
# The points given for a constrained zonotope are near it

## Inputs
* `S` – the set
* `tol` – the tolerance
* `P` – the points
* `X` – the solver's factors

## Hypotheses
* none

## Conclusion
* for every point that is given, a point of the set that differs from it in no coordinate by more
  than the tolerance, or that share of the coordinate
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- =======================================  MAIN THEOREM  ======================================= --

theorem ExactConZonotope.pointsCertified_near {S : ExactConZonotope} {tol : 𝕋}
    {P X : Array (Array 𝕋)} : -- --- CONCL ---
    ∀ Q ∈ S.pointsCertified tol P X, ∀ p ∈ Q, ∃ q ∈ S.toSet, ∀ i : Fin S.n,
      |q i - toReal (p.getD i zero)| ≤
        toReal tol * max 1 |toReal (p.getD i zero)| := by -- --- PROOF ---
  intro Q hQ p hp
  simp only [ExactConZonotope.pointsCertified, Option.mem_def, Option.ite_none_right_eq_some,
    Option.some.injEq, List.all_eq_true, List.mem_range] at hQ
  obtain ⟨hall, rfl⟩ := hQ
  obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hp
  obtain ⟨q, hq, hd⟩ := ExactConZonotope.memberCertified_sound (hall k hk)
  refine ⟨q, hq, fun i => ?_⟩
  have hi : (i : ℕ) < S.n := i.isLt
  have := hd i
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map, List.getElem?_toArray,
    List.getElem?_range hi, Option.map_some, Option.getD_some, Array.getElem?_eq_getElem hk] at this
  push_cast at this
  rw [ToRat.toReal_toRat, ToRat.toReal_toRat] at this
  simpa only [Array.getD_eq_getD_getElem?] using this

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
