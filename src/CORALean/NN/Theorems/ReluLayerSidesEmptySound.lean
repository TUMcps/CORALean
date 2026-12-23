module

public import CORALean.NN.Operations.ReluLayerSidesEmpty
public import CORALean.NN.Theorems.ReluLayerHoldChainReal
public import CORALean.NN.Theorems.ReluLayerReluRowsEncloseChain

@[expose] public section

/-!
# A set whose sides are empty has no input on them

An input of the set on every side is on the sides of the other neurons, so the chain held there is
the network at it and keeps its side (`ReluLayer.hold_chainReal`), and the side's row holds at some
factors in `[-1, 1]` (`ReluLayer.reluRows_encloseChain`). But a row with `e + ∑ⱼ |aⱼ| < 0` holds at
none.

## Inputs
* `n` – the inputs
* `L` – the layers
* `s` – the neurons whose errors get a generator, one entry per ReLU layer
* `Z` – the input set
* `σ` – the sides
* `β` – the input's weights in the set
* `z` – an input of the network

## Hypotheses
* `h` – a side is certainly empty on the set
* `hβ` – the weights lie in `[-1, 1]`
* `hz` – `z` is the set's point at the weights

## Conclusion
* `z` is not on every side
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A row that is certainly empty holds at no factors in `[-1, 1]`. -/
private theorem ReluLayer.aux_rowEmpty {R : Array 𝕋 × 𝕋} (h : ReluLayer.step_rowEmpty R = true)
    (m : ℕ) {β : ℕ → ℝ} (hβ : ∀ j, |β j| ≤ 1) : -- --- CONCL ---
    ¬SetBasedNet.RowsHoldAt [R] m β := by -- --- PROOF ---
  intro hR
  have h1 := toReal_lt_of_ltStrict h
  have h2 := add_le_addUp R.2 (sumUp fun g : Fin R.1.size => absolute R.1[g])
  have h3 := sum_le_sumUp fun g : Fin R.1.size => absolute R.1[g]
  have h4 := hR R (List.mem_singleton.mpr rfl)
  rw [toReal_zero] at h1
  -- the row is at least minus the sum of its magnitudes, whatever it is read over
  have h5 : ∀ g, |toReal (R.1.getD g zero) * β g| ≤ |toReal (R.1.getD g zero)| := fun g => by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hβ g)
  have h6 : ∑ g ∈ Finset.range m, |toReal (R.1.getD g zero)| ≤
      ∑ g : Fin R.1.size, toReal (absolute R.1[g]) := by
    have e1 : ∑ g : Fin R.1.size, toReal (absolute R.1[g]) =
        ∑ g ∈ Finset.range R.1.size, |toReal (R.1.getD g zero)| := by
      rw [Finset.sum_range]
      exact Finset.sum_congr rfl fun g _ => by
        rw [toReal_absolute, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem g.2]; rfl
    rw [e1]
    -- beyond the row's size the entries are zero
    rw [← Finset.sum_subset (Finset.inter_subset_left (s₂ := Finset.range R.1.size))
      (fun g hg hg' => ?_)]
    · exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        fun _ _ _ => abs_nonneg _
    · have hs : R.1.size ≤ g := by
        by_contra hlt
        exact hg' (Finset.mem_inter.mpr ⟨hg, Finset.mem_range.mpr (not_le.mp hlt)⟩)
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hs, Option.getD_none, toReal_zero,
        abs_zero]
  have h7 : -∑ g ∈ Finset.range m, |toReal (R.1.getD g zero)| ≤
      ∑ g ∈ Finset.range m, toReal (R.1.getD g zero) * β g := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun g _ => (neg_le_neg (h5 g)).trans (neg_abs_le _)
  linarith


-- =======================================  MAIN THEOREM  ======================================= --

theorem ReluLayer.sidesEmpty_sound {n : ℕ} {L : List (ReluLayer 𝕋)} {s : List (GraphSlots 𝕋)}
    {Z : Zonotope (Vec 𝕋 n)} {σ : List SetBasedNet.Side}
    (h : ReluLayer.sidesEmpty n L s Z σ = true) {β : ℕ → ℝ} (hβ : ∀ j, |β j| ≤ 1) {z : Vec ℝ n}
    (hz : Z.ContainsAt (fun j => β j.1) z) : -- --- CONCL ---
    ¬∀ a ∈ σ, ReluLayer.HoldsSide n L a z := by -- --- PROOF ---
  intro hσ
  obtain ⟨a, ha, hrow⟩ := List.any_eq_true.mp h
  -- the chain held on the other sides keeps the side of `a`
  have hheld := (ReluLayer.hold_chainReal n L (σ.filter fun b => b.1 ≠ a.1 ∨ b.2.1 ≠ a.2.1)
    fun b hb => hσ b (List.mem_filter.mp hb).1).2 a (hσ a ha)
  -- so its row holds at some factors
  obtain ⟨-, γ, hγ, -, -, hrows⟩ := ReluLayer.reluRows_encloseChain n
    (ReluLayer.hold L (σ.filter fun b => b.1 ≠ a.1 ∨ b.2.1 ≠ a.2.1)) s [] [a] Z β z hβ hz
    fun b hb => by rw [List.mem_singleton] at hb; exact hb ▸ hheld
  exact ReluLayer.aux_rowEmpty hrow _ hγ fun R hR =>
    hrows R (List.mem_append_right _ (by simpa using hR))

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
