module

public import CORALean.ContSet.ConZonotope.Float.Operations.IsDisjointHPolytopeLP
public import CORALean.ContSet.ConZonotope.Float.Theorems.ExcessHPolytopeSound

@[expose] public section

/-!
# `ConZonotope.isDisjointHPolytopeLP` is sound

A common point of the sets has the excess `0` (`excessHPolytope_sound`), so neither a program proved
empty nor a proved lower bound above a positive threshold leaves one.

## Inputs
* `boxRows` – whether the bounds of the factors enter as rows
* `cZ` – constrained zonotope
* `P` – H-polytope
* `ε` – threshold

## Hypotheses
* `h` – the test answers `true`

## Conclusion
* the sets share no point
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem ConZonotope.isDisjointHPolytopeLP_sound {boxRows : Bool} {cZ : ConZonotope 𝕋 (Vec 𝕋 n)}
    {P : HPolytope 𝕋 (Vec 𝕋 n)} {ε : 𝕋}
    (h : cZ.isDisjointHPolytopeLP boxRows P ε = true) : -- --- CONCL ---
    Disjoint cZ.toSet P.toSet := by -- --- PROOF ---
  unfold ConZonotope.isDisjointHPolytopeLP at h
  split at h
  case h_2 => simp at h
  case h_1 q hq =>
    rw [Set.disjoint_left]
    intro x hx hxP
    -- the polytope denotes its stored rows
    have hP : P.isErrFree = true := by
      by_contra hn
      simp [ConZonotope.excessHPolytope, Bool.eq_false_iff.mpr hn, bind, Except.bind, throw,
        throwThe, MonadExceptOf.throw] at hq
    have hfree := HPolytope.errFree_of_isErrFree hP
    rw [HPolytope.toSet_eq_nominal hfree.1, HPolytope.mem_nominal_iff_exact hfree.2] at hxP
    -- a common point has the excess `0`
    obtain ⟨he, hl⟩ := ConZonotope.excessHPolytope_sound hq hx (t := 0) hxP.2
      fun i => (hxP.1 i).trans (le_add_of_nonneg_right le_rfl)
    simp only [ConZonotope.step_provesApart, he, Bool.false_or, Bool.and_eq_true,
      Option.any_eq_true] at h
    obtain ⟨hε, v, hv, hle⟩ := h
    have h1 := toReal_lt_of_ltStrict hε
    rw [toReal_zero] at h1
    linarith [hl v hv, toReal_le_of_le hle]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
