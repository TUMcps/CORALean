module

public import CORALean.NN.Operations.GraphActElementary
public import CORALean.NN.Layers.Theorems.ExpChordRelaxationEncloses
public import CORALean.NN.Layers.Theorems.ReciprocalRelaxationEncloses
public import CORALean.NN.Layers.Theorems.CubeRelaxationEncloses
public import CORALean.NN.Layers.Theorems.InverseRelaxationEncloses
public import CORALean.NN.Layers.Theorems.ReluRelaxationEncloses
public import CORALean.NN.Layers.Theorems.PowLeCubeUp
public import CORALean.NN.Layers.Theorems.CubeDownLePow

@[expose] public section

/-!
# An elementary activation of a graph network encloses its function

The line on every box of the domain (`expChordRelaxation_enclosesWhere`, `inverseRelaxation`'s
above zero, the others everywhere) and the box of a rising activation's outputs, so
`GraphNet.evaluateGraph_containsAt` applies to a network of these layers.

## Inputs
* `m` – the neurons
* `f` – the activation
* `p` – the steps of the roots
* `τ` – the least width of `exp`'s chord
* `w` – the margin of the line
* `reads` – the share of the source's box
* `slots` – the neurons with a generator

## Hypotheses
* `hw` – the line's margin is not negative
* `hreads` – nor the share

## Conclusion
* the activation is an image of the exact one
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- `expUp k` bounds everything up to the step's bound. -/
private theorem GraphAct.aux_expBound (k : ℕ) (hk : 1 ≤ k) : -- --- CONCL ---
    toReal (GraphAct.step_expBound k : 𝕋) ≤ 2 ^ k / 2 := by -- --- PROOF ---
  -- each doubling rounds down
  have h : ∀ j, toReal ((fun x => addDown x x)^[j] (one : 𝕋)) ≤ 2 ^ j := by
    intro j
    induction j with
    | zero => simp [toReal_one]
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      refine (addDown_le_add _ _).trans ?_
      rw [pow_succ]
      linarith
  refine (h (k - 1)).trans (le_of_eq ?_)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left, pow_add]
  ring


-- =======================================  MAIN THEOREM  ======================================= --

theorem GraphAct.elementary_images {m : ℕ} (f : GraphElementary) (p : ℕ) (τ : 𝕋) {w : 𝕋}
    (hw : 0 ≤ toReal w) {reads : Option 𝕋} (hreads : ∀ s, reads = some s → 0 ≤ toReal s)
    (slots : GraphSlots 𝕋) : -- --- CONCL ---
    (GraphAct.elementary (m := m) f p τ w reads slots).Images
      (Real.GraphAct.elementwise fun _ => f.apply) := by -- --- PROOF ---
  -- the box of a neuron's inputs lies in the domain
  refine .elementwise slots hreads (fun I hd i t hl hu => ?_) fun r hr I hd t ht i => ?_
  · cases f with
    | exp k =>
      simp only [GraphAct.step_sound, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hd
      exact (expChordRelaxation_enclosesWhere k p τ hw).sound
        ((toReal_le_of_le (hd.2 i (List.mem_finRange i))).trans (GraphAct.aux_expBound k hd.1))
        hl hu
    | reciprocal => exact (reciprocalRelaxation_encloses p hw).sound hl hu
    | cube => exact (cubeRelaxation_encloses p hw).sound hl hu
    | inverse =>
      simp only [GraphAct.step_sound, List.all_eq_true] at hd
      refine (inverseRelaxation_encloses p hw).sound ?_ hl hu
      have h0 := toReal_lt_of_ltStrict (hd i (List.mem_finRange i))
      rwa [toReal_zero] at h0
    | relu => exact (reluRelaxation_encloses reluSlope).sound hl hu
  -- the outputs of a rising activation lie in its box
  · cases f with
    | exp k =>
      obtain rfl := Option.some.inj hr
      simp only [GraphAct.step_sound, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hd
      refine ⟨(expDown_le k _).trans (Real.exp_le_exp.2 (ht i).1),
        (Real.exp_le_exp.2 (ht i).2).trans (le_expUp k _ ?_)⟩
      exact (toReal_le_of_le (hd.2 i (List.mem_finRange i))).trans (GraphAct.aux_expBound k hd.1)
    | cube =>
      -- the cube is rising, its ends rounded outward
      obtain rfl := Option.some.inj hr
      have h3 : ∀ a b : ℝ, a ≤ b → a ^ 3 ≤ b ^ 3 := fun a b h =>
        (Odd.strictMono_pow (R := ℝ) (⟨1, rfl⟩ : Odd 3)).monotone h
      exact ⟨(cubeDown_le_pow _).trans (h3 _ _ (ht i).1),
        (h3 _ _ (ht i).2).trans (pow_le_cubeUp _)⟩
    | relu =>
      obtain rfl := Option.some.inj hr
      show toReal (maximum (I.inf i) zero) ≤ max (t i) 0 ∧
        max (t i) 0 ≤ toReal (maximum (I.sup i) zero)
      simp only [toReal_maximum, toReal_zero]
      exact ⟨max_le_max (ht i).1 le_rfl, max_le_max (ht i).2 le_rfl⟩
    | reciprocal => exact absurd hr (by simp [GraphAct.step_range])
    | inverse => exact absurd hr (by simp [GraphAct.step_range])

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
