module

public import CORALean.Global.LinProg.Certify.Operations.InHullCertified
public import CORALean.Global.LinProg.Certify.Theorems.HullWeightsSound

@[expose] public section

/-!
# `inHullCertified` proves membership in the hull

Whatever the solver answered: a `true` comes with exact weights (`hullWeights_sound`).

## Inputs
* `points` – the points
* `x` – the point

## Hypotheses
* `h` – `inHullCertified` answers `true`

## Conclusion
* `x` is in the convex hull of the points
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]

namespace LinProg


-- =======================================  MAIN THEOREM  ======================================= --

theorem inHullCertified_sound {points : Array (Array 𝕋)} {x : Array 𝕋}
    (h : inHullCertified points x = .ok true) : -- --- CONCL ---
    hullPoint x.size x ∈
      convexHull ℝ (hullPoint x.size '' {v | v ∈ points}) := by -- --- PROOF ---
  unfold inHullCertified at h
  split at h
  · exact absurd h (by simp [pure, Except.pure])
  · cases hrs : linprogFloat (hullProgramFloat points x)
        [(hullProgramFloat points x).f] with
    | error e => simp only [hrs] at h; exact absurd h (by simp [bind, Except.bind])
    | ok rs =>
      simp only [hrs, bind, Except.bind, pure, Except.pure, Except.ok.injEq, List.any_eq_true,
        Bool.and_eq_true] at h
      -- one of the two supports has weights
      obtain ⟨r, _, _, noise, _, hw⟩ := h
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hw
      exact hullWeights_sound w hw

end LinProg

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
