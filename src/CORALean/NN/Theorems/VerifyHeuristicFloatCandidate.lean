module

public import CORALean.NN.Operations.VerifyHeuristicFloat
public import CORALean.Global.Float.SoundFloatArithmetic

@[expose] public section

/-!
# A neuron the float heuristics score is a candidate to split

`SetBasedNet.computeHeuristic` scores neuron `i` only if it was not split before (no id among
`splits` has `firstId + i` as its absolute value) and, with `onlyUnstable`, only if its bounds are
certified to straddle zero, `l_i < 0 < u_i` in the reals. The score itself is a heuristic: verify
reads it only to choose what to split, and any choice keeps the branch and bound sound, so the
choice of the candidates is what there is to prove.

## Inputs
* `name` – the heuristic
* `l` – lower bounds
* `u` – upper bounds
* `er` – approximation errors
* `s` – sensitivities
* `grad` – gradients of the F-radius
* `offset` – CORA's offset of a gradient score
* `splits` – the signed ids of the neurons split before
* `firstId` – the id of the first neuron
* `onlyUnstable` – whether a stable neuron is no candidate
* `i` – the neuron

## Hypotheses
* `h` – neuron `i` has a score

## Conclusion
* with `onlyUnstable` its bounds straddle zero, and it was not split before
-/

-- Authors:       Claude Opus 5.5
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem SetBasedNet.computeHeuristic_candidate (name : String) (l u er s grad : Vec 𝕋 n)
    (offset : 𝕋) (splits : List ℤ) (firstId : ℕ) (onlyUnstable : Bool) (i : Fin n)
    (h : (SetBasedNet.computeHeuristic name l u er s grad offset splits firstId onlyUnstable
      i).isSome) : -- --- CONCL ---
    (onlyUnstable = true → toReal (l i) < 0 ∧ 0 < toReal (u i)) ∧
      ∀ id ∈ splits, id.natAbs ≠ firstId + i.val := by -- --- PROOF ---
  have hc : ¬((onlyUnstable && !(ltStrict (l i) zero && ltStrict zero (u i))) ||
      splits.any fun id => decide (id.natAbs = firstId + i.val)) = true := by
    intro hc
    simp only [SetBasedNet.computeHeuristic, hc, if_true, Option.isSome_none,
      Bool.false_eq_true] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true,
    decide_eq_true_eq, not_or, not_exists, not_and] at hc
  obtain ⟨hst, hsp⟩ := hc
  refine ⟨fun hu => ?_, fun id hid heq => hsp id hid heq⟩
  have hb : (ltStrict (l i) zero && ltStrict zero (u i)) = true := by
    cases hlu : (ltStrict (l i) zero && ltStrict zero (u i))
    · exact absurd hlu (hst hu)
    · rfl
  rw [Bool.and_eq_true] at hb
  have h1 := toReal_lt_of_ltStrict hb.1
  have h2 := toReal_lt_of_ltStrict hb.2
  rw [toReal_zero] at h1 h2
  exact ⟨h1, h2⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
