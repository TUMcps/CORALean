module

public import CORALean.Specification.SyntaxTree.Operations.ContractFloat
public import CORALean.Specification.SyntaxTree.Theorems.BackpropagationFloatSound
public import CORALean.Specification.SyntaxTree.Theorems.BuildFloatSound
public import CORALean.Specification.SyntaxTree.Theorems.EnclosesOfSoundFloat

@[expose] public section

/-!
# The contraction keeps every solution

For every point of the box the value of the expression lies in the range `SyntaxTree.contractFloat`
returns; if it lies in the target, the outcome is a box and holds the point. An outcome without a
box therefore certifies that no point of the box takes a value in the target.

## Inputs
* `p` – tuning of the elementary functions
* `k` – tuning of `π` and of the Newton steps
* `steps` – Newton steps of the roots
* `s` – expression
* `target` – interval of the wanted values

## Hypotheses
* none

## Conclusion
* range and contracted box
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ} {B : Float.Interval
    (Vec 𝕋 n)}


-- =======================================  MAIN THEOREM  ======================================= --

theorem SyntaxTree.contractFloat_sound (p k steps : ℕ) (s : SyntaxTree.Shape 𝕋 n)
    (target : Float.SyntaxTree.Dom 𝕋) : -- --- CONCL ---
    ∀ r ∈ SyntaxTree.contractFloat p k steps s B target, ∀ x, Float.SyntaxTree.IsInBox B x →
      r.1.contains (s.eval x) ∧ (target.contains (s.eval x) →
        ∃ I, r.2 = .ok I ∧ Float.SyntaxTree.IsInBox I x) := by -- --- PROOF ---
  intro r hr x hx
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hr
  obtain ⟨h1, h2⟩ := SyntaxTree.buildFloat_sound p k steps s t ht
  have hv := SyntaxTree.encloses_of_soundFloat h1 x hx
  rw [h2] at hv
  refine ⟨hv, fun hs => ?_⟩
  refine SyntaxTree.backpropagationFloat_sound t h1 _ ⟨?_, ?_⟩ hx hx ?_
  · simp only [Float.Interval.intersection, toReal_maximum]; exact le_max_right _ _
  · simp only [Float.Interval.intersection, toReal_minimum]; exact min_le_right _ _
  · rw [h2]
    constructor
    · simp only [Float.Interval.intersection, toReal_maximum]; exact max_le hs.1 hv.1
    · simp only [Float.Interval.intersection, toReal_minimum]; exact le_min hs.2 hv.2

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
