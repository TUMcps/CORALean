module

public import CORALean.NN.Operations.CrownNetWithNode
public import CORALean.NN.Definitions.CrownNetTraces
public import CORALean.NN.Definitions.CrownNetMeets
public import CORALean.NN.Theorems.CrownNetBackwardBoundLeFloat
public import CORALean.NN.Layers.Definitions.ReluUnless
public import CORALean.NN.Layers.Theorems.CrownReluLinesHold

@[expose] public section

/-!
# CROWN's backward bound holds on a node, at any slopes and multipliers

A chain traced from `x` to `y`, `x` in the node of the splits `σ`, has an exact counterpart whose
bounds, lines and rows hold there: the split neurons' inputs lie in their cut bounds, the lines hold
at any lower slope (`crownReluLines_holds`), and `max(β, 0) σ z ≤ 0`. So `CrownNet.backwardBound_le`
applies: weak duality over the node's inputs. Slopes and multipliers may come from anywhere.

## Inputs
* `F` – the chain
* `σ` – the signs of the splits
* `α` – the slopes
* `β` – the multipliers
* `Λ` – the row on the outputs
* `x₀` – the box's center
* `r` – the box's radius
* `x` – a point of the box
* `y` – its output

## Hypotheses
* `hx` – the point lies in the box
* `h` – the chain traces `x` to `y`
* `hσ` – the point lies in the node

## Conclusion
* the bound of the row at the node is at most the row at `y`
-/

-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n k : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- An entry of a vector built entry by entry. -/
private theorem CrownNet.aux_get_ofFn {α : Type} {m : ℕ} (f : Fin m → α) (j : Fin m) :
    (Vector.ofFn f).get j = f j := by
  rw [Vector.get]
  simp

/-- The lines of a neuron hold on its box, carried on or not. -/
private theorem CrownNet.aux_lines (p : Bool) (alpha : Option 𝕋) (l u : 𝕋) {t : ℝ}
    (hl : toReal l ≤ t) (hu : t ≤ toReal u) : -- --- CONCL ---
    toReal (crownNeuronLines p alpha l u).1 * t + toReal (crownNeuronLines p alpha l u).2.1
        ≤ Real.reluUnless p t ∧
      Real.reluUnless p t ≤ toReal (crownNeuronLines p alpha l u).2.2.1 * t
        + toReal (crownNeuronLines p alpha l u).2.2.2 := by -- --- PROOF ---
  cases p
  · simpa [crownNeuronLines, Real.reluUnless] using crownReluLines_holds alpha l u hl hu
  · simp [crownNeuronLines, Real.reluUnless, toReal_one, toReal_zero]

/-- The exact counterpart of a traced chain at a node that holds the input. -/
private theorem CrownNet.aux_images {n k : ℕ} (F : CrownNet 𝕋 n k) (σ : List (Array SignType))
    (α β : List (Array 𝕋)) {x : Vec ℝ n} {y : Vec ℝ k} (h : F.Traces x y)
    (hσ : F.Meets σ x) : -- --- CONCL ---
    ∃ R, (F.withNode σ α β).Images R ∧ R.Holds x ∧ R.eval x = y := by -- --- PROOF ---
  induction F generalizing σ α β with
  | nil => exact ⟨.nil, .nil, trivial, h.symm⟩
  | linear W b rest ih =>
    obtain ⟨R, hR, hv, he⟩ := ih σ α β h hσ
    exact ⟨_, .linear hR, hv, he⟩
  | split m rest ih => exact ih σ α β h hσ
  | act p l u sl bl su bu rest ih =>
    obtain ⟨R, hR, hv, he⟩ := ih σ.tail α.tail β.tail h.2 hσ.2
    -- the bounds cut at zero hold the split neurons' inputs
    let lo : Vec 𝕋 _ := fun i => if (σ.headD #[]).getD i.val 0 = -1 then
      maximum (l i) (minimum (u i) zero) else l i
    let up : Vec 𝕋 _ := fun i => if (σ.headD #[]).getD i.val 0 = 1 then
      minimum (u i) (maximum (lo i) zero) else u i
    have hbox : ∀ i, toReal (lo i) ≤ x i ∧ x i ≤ toReal (up i) := by
      intro i
      obtain ⟨h1, h2⟩ := h.1 i
      obtain ⟨h3, h4⟩ := hσ.1 i
      constructor
      · by_cases hs : (σ.headD #[]).getD i.val 0 = -1
        · simp only [lo, if_pos hs, toReal_maximum, toReal_minimum, toReal_zero]
          exact max_le h1 ((min_le_right _ _).trans (h4 hs))
        · simp only [lo, if_neg hs]
          exact h1
      · by_cases hs : (σ.headD #[]).getD i.val 0 = 1
        · simp only [up, if_pos hs, toReal_maximum, toReal_minimum, toReal_zero]
          exact le_min h2 ((h3 hs).trans (le_max_right _ _))
        · simp only [up, if_neg hs]
          exact h2
    -- the chain with the ReLU at its lines, which hold on the cut bounds
    let ln := fun i => crownNeuronLines (p i) (α.headD #[])[i.val]? (lo i) (up i)
    have hact : ∃ R', (CrownNet.act p lo up (fun i => (ln i).1) (fun i => (ln i).2.1)
          (fun i => (ln i).2.2.1) (fun i => (ln i).2.2.2)
          (rest.withNode σ.tail α.tail β.tail)).Images R' ∧ R'.Holds x ∧ R'.eval x = y :=
      ⟨_, .act (fun i => Real.reluUnless (p i)) hR, ⟨hbox, fun i _ hl hu =>
        CrownNet.aux_lines _ _ _ _ hl hu, hv⟩, he⟩
    unfold CrownNet.withNode
    simp only [CrownNet.aux_get_ofFn]
    split_ifs
    · exact hact
    · -- the multipliers' rows are at most zero on the splits' sides
      obtain ⟨R', hR', hv', he'⟩ := hact
      refine ⟨_, .split hR', ⟨fun i => ?_, hv'⟩, he'⟩
      obtain ⟨h3, h4⟩ := hσ.1 i
      have hb : 0 ≤ toReal (maximum ((β.headD #[]).getD i.val zero) (zero : 𝕋)) := by
        rw [toReal_maximum, toReal_zero]
        exact le_max_right _ _
      beta_reduce
      split_ifs with h5 h6
      · exact mul_nonpos_of_nonneg_of_nonpos hb (h3 h5)
      · rw [toReal_neg]
        nlinarith [h4 h6]
      · rw [toReal_zero, zero_mul]


-- =======================================  MAIN THEOREM  ======================================= --

theorem CrownNet.withNode_backwardBound_le (F : CrownNet 𝕋 n k) (σ : List (Array SignType))
    (α β : List (Array 𝕋)) (Λ : Vec 𝕋 k) (x₀ r : Vec 𝕋 n) {x : Vec ℝ n} {y : Vec ℝ k}
    (hx : ∀ j, |x j - toReal (x₀ j)| ≤ toReal (r j)) (h : F.Traces x y)
    (hσ : F.Meets σ x) : -- --- CONCL ---
    toReal ((F.withNode σ α β).backwardBound Λ x₀ r) ≤
      ∑ i, toReal (Λ i) * y i := by -- --- PROOF ---
  obtain ⟨R, hR, hv, rfl⟩ := CrownNet.aux_images F σ α β h hσ
  exact CrownNet.backwardBound_le hR Λ x₀ r x hx hv

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
