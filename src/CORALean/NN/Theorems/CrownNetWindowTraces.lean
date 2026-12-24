module

public import CORALean.NN.Definitions.CrownNetTraces
public import CORALean.NN.Operations.CrownNetWindow
public import CORALean.NN.Theorems.CrownNetAlphaBoundLe
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# The window of a chain computes its values

Where the chain maps `x` to `y`, every ReLU input in its bounds, the window maps the entries of `x`
at its slots to those of `y`, zero in the empty slots, and every ReLU input of the window lies in
the window's bounds.

## Inputs
* `n` – the inputs of the chain
* `k` – its outputs
* `F` – the chain
* `I` – slots of the inputs
* `O` – slots of the outputs of every linear layer
* `x` – input of the chain
* `y` – its output

## Hypotheses
* `h` – the chain traces `x` to `y`

## Conclusion
* the window, where it holds every input that it reads, traces the slots' entries
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A map that keeps the empty slot's value commutes with the gather. -/
private theorem aux_gather_map {α β : Type} {n : ℕ} (f : α → β) (z : α) (I : Array (Option ℕ))
    (x : Fin n → α) (s : Fin I.size) :
    f (gatherSlots z I x s) = gatherSlots (f z) I (fun j => f (x j)) s := by
  rw [gatherSlots, gatherSlots]
  split
  · split_ifs <;> rfl
  · rfl

/-- A sum over the slots is the sum over the entries where every other term vanishes. -/
private theorem aux_sum {n : ℕ} (I : Array (Option ℕ)) (hI : (I.toList.filterMap id).Nodup)
    (f : Fin n → ℝ) (hf : ∀ j : Fin n, some j.val ∈ I.toList ∨ f j = 0) : -- --- CONCL ---
    ∑ s, gatherSlots 0 I f s = ∑ j, f j := by -- --- PROOF ---
  -- the slots as a list
  have key : ∀ l : List (Option ℕ), (l.filterMap id).Nodup →
      (l.map fun o => match o with
        | some j => if h : j < n then f ⟨j, h⟩ else 0
        | none => 0).sum = ∑ j : Fin n, if some j.val ∈ l then f j else 0 := by
    intro l
    induction l with
    | nil => intro; simp
    | cons o l ih =>
      intro hl
      cases o with
      -- an empty slot adds nothing
      | none => simpa using ih (by simpa using hl)
      | some a =>
        simp only [List.filterMap_cons, id_eq, List.nodup_cons, List.mem_filterMap,
          exists_eq_right] at hl
        rw [List.map_cons, List.sum_cons, ih hl.2]
        dsimp only
        by_cases ha : a < n
        · rw [dif_pos ha, ← Finset.sum_erase_add _ _ (Finset.mem_univ (⟨a, ha⟩ : Fin n)),
            ← Finset.sum_erase_add (f := fun j : Fin n => if some j.val ∈ some a :: l then f j
              else 0) _ (Finset.mem_univ (⟨a, ha⟩ : Fin n))]
          rw [if_neg hl.1, if_pos List.mem_cons_self, add_zero, add_comm]
          congr 1
          refine Finset.sum_congr rfl fun j hj => ?_
          have : j.val ≠ a := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
          simp [this]
        · rw [dif_neg ha, zero_add]
          refine Finset.sum_congr rfl fun j _ => ?_
          have : j.val ≠ a := fun h => ha (h ▸ j.isLt)
          simp [this]
  -- the slots of the array are that list
  have h1 : ∑ s, gatherSlots 0 I f s = (I.toList.map fun o => match o with
      | some j => if h : j < n then f ⟨j, h⟩ else 0
      | none => 0).sum := by
    rw [← Fin.sum_univ_fun_getElem]
    exact Fintype.sum_equiv (finCongr (by simp)) _ _ fun s => rfl
  rw [h1, key _ hI]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rfl
  · exact ((hf j).resolve_left h).symm


-- =======================================  MAIN THEOREM  ======================================= --

theorem CrownNet.window_traces {n k : ℕ} (F : CrownNet 𝕋 n k) (I : Array (Option ℕ))
    (O : List (Array (Option ℕ))) {x : Vec ℝ n} {y : Vec ℝ k} (h : F.Traces x y) : -- --- CONCL ---
    ∀ w ∈ F.window I O,
      w.2.Traces (gatherSlots 0 I x) (gatherSlots 0 w.1 y) := by -- --- PROOF ---
  intro w hw
  have hz : ∀ {m : ℕ} (J : Array (Option ℕ)) (v : Vec 𝕋 m) (s : Fin J.size),
      toReal (gatherSlots zero J v s) = gatherSlots 0 J (fun j => toReal (v j)) s := fun J v s => by
    rw [aux_gather_map toReal, toReal_zero]
  induction F generalizing I O with
  | nil =>
    simp only [window, Option.mem_def, Option.some.injEq] at hw
    subst hw
    subst h
    rfl
  | @linear n m k W b rest ih =>
    cases O with
    | nil => simp [window] at hw
    | cons J O =>
      simp only [window, Option.mem_def] at hw
      split_ifs at hw with hc
      obtain ⟨⟨K, G⟩, hG, rfl⟩ := Option.map_eq_some_iff.mp hw
      have ih := ih J O h ⟨K, G⟩ hG
      simp only [step_covers, decide_eq_true_eq] at hc
      obtain ⟨hI, hc⟩ := hc
      -- the window's layer gives the values of its slots
      have hv : (fun s => ∑ t, toReal (gatherSlots (fun _ => zero) J
          (fun i => gatherSlots zero I (W i)) s t) * gatherSlots 0 I x t +
            toReal (gatherSlots zero J b s)) =
          gatherSlots 0 J fun i => ∑ j, toReal (W i j) * x j + toReal (b i) := by
        funext s
        simp only [gatherSlots]
        cases hr : J[s] with
        | none => simp [toReal_zero]
        | some r =>
          -- a slot of a row: its entry at the input slots is its full dot product
          by_cases hm : r < m
          · simp only [dif_pos hm]
            -- the bias stays; of the weights' product
            congr 1
            -- every entry not read by a slot has weight zero
            rw [← aux_sum I hI (fun j => toReal (W ⟨r, hm⟩ j) * x j) fun j => ?_]
            · refine Finset.sum_congr rfl fun t _ => ?_
              simp only [gatherSlots]
              split
              · split_ifs
                · rfl
                · rw [toReal_zero, zero_mul]
              · rw [toReal_zero, zero_mul]
            -- an input that no slot holds: the window's check gives the weight zero
            · refine (hc r ?_ hm j).imp_right fun h0 => ?_
              · exact List.mem_filterMap.mpr ⟨some r, by rw [← hr]; simp, rfl⟩
              · rw [Bool.and_eq_true] at h0
                have hW : toReal (W ⟨r, hm⟩ j) = 0 := le_antisymm
                  (by simpa [toReal_zero] using toReal_le_of_le h0.1)
                  (by simpa [toReal_zero] using toReal_le_of_le h0.2)
                rw [hW, zero_mul]
          · simp [dif_neg hm, toReal_zero]
      show G.Traces _ _
      rw [hv]
      exact ih
  | split m rest ih =>
    simp only [window, Option.mem_def] at hw
    obtain ⟨⟨K, G⟩, hG, rfl⟩ := Option.map_eq_some_iff.mp hw
    exact ih I O h ⟨K, G⟩ hG
  -- the bounds and the ReLU, slot by slot
  | act p l u sl bl su bu rest ih =>
    simp only [window, Option.mem_def] at hw
    obtain ⟨⟨K, G⟩, hG, rfl⟩ := Option.map_eq_some_iff.mp hw
    refine ⟨fun s => ?_, ?_⟩
    · rw [hz, hz]
      simp only [gatherSlots]
      split
      · split_ifs with hj
        · exact h.1 _
        · exact ⟨le_rfl, le_rfl⟩
      · exact ⟨le_rfl, le_rfl⟩
    -- the ReLU of an empty slot is zero
    · have he : (fun s => Real.reluUnless (gatherSlots false I p s) (gatherSlots 0 I x s)) =
          gatherSlots 0 I fun i => Real.reluUnless (p i) (x i) := by
        funext s
        simp only [gatherSlots]
        split
        · split_ifs
          · rfl
          · simp [Real.reluUnless, Real.relu]
        · simp [Real.reluUnless, Real.relu]
      show G.Traces _ _
      rw [he]
      exact ih I O h.2 ⟨K, G⟩ hG

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
