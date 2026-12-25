module

public import CORALean.HybridDynamics.Theorems.CheckSoundBranchesFloatSound
public import CORALean.HybridDynamics.Theorems.ReachSoundFloatOuter

@[expose] public section

/-!
# A verified `HybridAutomaton.reachSoundFloat` satisfies the specifications on every run

Every state of every run up to `tFinal`, the states after the jumps among them, satisfies every
specification of its location whose window holds its time. A reach that fails or does not finish
has no branches, so nothing is verified. Runs into a final location are not followed. With
`checkFlow` the stays before a jump are positive.

## Inputs
* `HA` – hybrid automaton
* `options` – reach options
* `tStart` – start time
* `ℓ₀` – initial location
* `X₀` – initial bundle
* `specs` – specifications with their locations
* `T` – length of the run
* `ℓ` – location at its end
* `x` – initial state
* `y` – state at its end

## Hypotheses
* `hx` – initial state in `X₀`
* `hrun` – run of length `T` from `x` to `y`
* `hT` – the run ends by `tFinal`

## Conclusion
* if the reach gives branches and they pass the check, every specification of `ℓ` whose window holds
  `tStart + T` holds at `y`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       25-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float CORALean.Float.SoundFloatArithmetic

variable {n : ℕ} {L 𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] [DecidableEq L]


-- =======================================  MAIN THEOREM  ======================================= --

theorem HybridAutomaton.reachSoundFloat_verified
    (HA : HybridAutomaton 𝒵[𝕋] (fun k => HPolytope 𝕋 (Vec 𝕋 k)) L 𝕋 n)
    (options : HybridSoundOptions L 𝕋 n) (tStart : 𝕋) (ℓ₀ : L) (X₀ : ZonoBundle (Vec 𝕋 n))
    (specs : List (List L × NeurNetContrSys.VerifySpec 𝕋 n)) {T : ℝ} {ℓ : L} {x y : Vec ℝ n}
    (hx : x ∈ X₀.toSet) (hrun : (HA.system options.final).IsRunAt options.checkFlow T ℓ₀ x ℓ y)
    (hT : toReal tStart + T ≤ toReal options.tFinal) : -- --- CONCL ---
    ∀ out ∈ HA.reachSoundFloat options tStart ℓ₀ X₀,
      HybridSoundBranch.checkFloat specs (ToRat.toRat tStart) (ToRat.toRat options.tFinal) out
        = true →
      ∀ s ∈ specs, (s.1 = [] ∨ ℓ ∈ s.1) →
        (∀ a ∈ s.2.window, toReal tStart + T ∈ Set.Icc (a.1 : ℝ) a.2) →
          s.2.spec.Holds {y} := by -- --- PROOF ---
  intro out hout h
  exact HybridSoundBranch.checkFloat_sound specs _ _ out h
    (HA.reachSoundFloat_outer options tStart ℓ₀ X₀ hx hrun hT out hout)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
