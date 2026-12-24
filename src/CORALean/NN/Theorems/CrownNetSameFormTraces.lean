module

public import CORALean.NN.Definitions.CrownNetTraces
public import CORALean.NN.Operations.CrownNetSameForm

@[expose] public section

/-!
# Neurons of the same form have the same value

Where `CrownNet.sameForm` finds two neurons to be the same, their exact values agree for every
input, so the bounds of one are bounds of the other without a widening.

## Inputs
* `n` – number of inputs
* `k` – number of neurons
* `F` – the chain up to the neurons
* `i` – a neuron
* `j` – another one
* `x` – an input of the chain
* `y` – its output

## Hypotheses
* `h` – the chain traces `x` to `y`
* `hs` – the two are found to be the same

## Conclusion
* both neurons have the same value
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- An output that picks an input has its value. -/
private theorem CrownNet.aux_picked {n k : ℕ} (F : CrownNet 𝕋 n k) {i : Fin k} {t : Fin n}
    {x : Vec ℝ n} {y : Vec ℝ k} (h : F.Traces x y) (ht : t ∈ F.step_picked i) : -- --- CONCL ---
    y i = x t := by -- --- PROOF ---
  induction F with
  | nil =>
    simp only [step_picked, Option.mem_def, Option.some.injEq] at ht
    rw [h, ht]
  | linear W b rest ih =>
    obtain ⟨s, hs, ht⟩ := Option.bind_eq_some_iff.mp ht
    split_ifs at ht with hb
    have hrow := List.find?_some ht
    simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq] at hrow
    rw [ih h hs]
    -- the row picks `t`, the bias is zero
    have e : ∀ l, toReal (W s l) = if l = t then 1 else 0 := fun l => by
      rw [← ToRat.toReal_toRat, hrow l]
      split_ifs <;> simp
    have eb : toReal (b s) = 0 := by rw [← ToRat.toReal_toRat, hb, Rat.cast_zero]
    simp [e, eb]
  | act => simp [step_picked] at ht
  | split => simp [step_picked] at ht


-- =======================================  MAIN THEOREM  ======================================= --

theorem CrownNet.sameForm_traces {n k : ℕ} (F : CrownNet 𝕋 n k) {i j : Fin k} {x : Vec ℝ n}
    {y : Vec ℝ k} (h : F.Traces x y) (hs : F.sameForm i j = true) : -- --- CONCL ---
    y i = y j := by -- --- PROOF ---
  induction F with
  | nil => rw [of_decide_eq_true hs]
  | linear W b rest ih =>
    rw [sameForm, Bool.or_eq_true] at hs
    rcases hs with hs | hs
    · exact ih h hs
    -- both pick an entry of this layer, and its rows agree
    split at hs
    · rename_i s t h1 h2
      rw [rest.aux_picked h h1, rest.aux_picked h h2]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
        true_implies] at hs
      simp only [← ToRat.toReal_toRat, hs.1, hs.2]
    · simp at hs
  | act p l u sl bl su bu rest ih => exact ih h.2 hs
  | split m rest ih => exact ih h hs

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
