module

public import CORALean.HybridDynamics.Operations.CheckSoundBranchesFloat
public import CORALean.Specification.Theorems.CheckSound
public import CORALean.Specification.Theorems.HoldsOfOuter

@[expose] public section

/-!
# A passed check of the branches holds at every state the branches cover

A state in a set of a branch of the location `ℓ`, at a time of the set, satisfies every
specification of `ℓ` whose window holds the time.

## Inputs
* `specs` – specifications with their locations
* `tStart` – start of the horizon
* `tFinal` – end of the horizon
* `out` – branches of a hybrid reach
* `ℓ` – location of the state
* `y` – state
* `t` – time of the state

## Hypotheses
* `h` – the check passed
* `hcov` – a set of a branch of `ℓ` holds the state, at the time

## Conclusion
* every specification of `ℓ` whose window holds `t` holds at `y`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       25-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float ContSetLike

variable {n : ℕ} {L 𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] [DecidableEq L]


-- =======================================  MAIN THEOREM  ======================================= --

theorem HybridSoundBranch.checkFloat_sound
    (specs : List (List L × NeurNetContrSys.VerifySpec 𝕋 n)) (tStart tFinal : ℚ)
    (out : List (HybridSoundBranch L (ZonoBundle (Vec 𝕋 n)) 𝕋)) {ℓ : L} {y : Vec ℝ n} {t : ℝ}
    (h : HybridSoundBranch.checkFloat specs tStart tFinal out = true)
    (hcov : ∃ b ∈ out, b.loc = ℓ ∧ ∃ w ∈ b.windows,
      y ∈ w.set.toSet ∧ t ∈ Set.Icc (SoundFloatArithmetic.toReal w.tlo)
        (SoundFloatArithmetic.toReal w.thi)) : -- --- CONCL ---
    ∀ s ∈ specs, (s.1 = [] ∨ ℓ ∈ s.1) →
      (∀ a ∈ s.2.window, t ∈ Set.Icc (a.1 : ℝ) a.2) → s.2.spec.Holds {y} := by -- --- PROOF ---
  intro s hs hloc hwin
  obtain ⟨b, hb, rfl, w, hw, hy, ht⟩ := hcov
  have hc := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp h).2 b hb) w hw) s hs
  -- the specification is active in the location
  have hact : (!decide (s.1 = [] ∨ b.loc ∈ s.1)) = false := by simp [hloc]
  -- and its window meets the times of the set, which hold `t`
  have hmeet : (s.2.window.all fun a => decide
      (a.1 ≤ ToRat.toRat w.thi ∧ ToRat.toRat w.tlo ≤ a.2)) = true := by
    cases hwd : s.2.window with
    | none => rfl
    | some a =>
      have hta := hwin a (by simp [hwd])
      refine decide_eq_true ⟨?_, ?_⟩
      · have : (a.1 : ℝ) ≤ (ToRat.toRat w.thi : ℝ) := by
          rw [ToRat.toReal_toRat]; exact hta.1.trans ht.2
        exact_mod_cast this
      · have : (ToRat.toRat w.tlo : ℝ) ≤ (a.2 : ℝ) := by
          rw [ToRat.toReal_toRat]; exact ht.1.trans hta.2
        exact_mod_cast this
  rw [hact, hmeet, Bool.not_true, Bool.false_or, Bool.false_or] at hc
  exact s.2.spec.holds_of_outer (Set.singleton_subset_iff.2 hy) (s.2.spec.check_sound w.set hc)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
