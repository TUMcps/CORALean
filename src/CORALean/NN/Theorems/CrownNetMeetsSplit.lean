module

public import CORALean.NN.Definitions.CrownNetMeets

@[expose] public section

/-!
# The two children of a node hold its inputs

The input of a neuron is at most zero or at least zero, so an input of the node lies in the child
with the sign of its side set. The layer and the neuron may be any.

## Inputs
* `F` – the chain
* `σ` – the signs of the node
* `j` – the layer of the neuron
* `i` – the neuron
* `x` – a point of the input space

## Hypotheses
* `h` – the input lies in the node

## Conclusion
* the input lies in the inactive or in the active child
-/

-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n k : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A sign set keeps the sides of a neuron where it is right for that neuron. -/
private theorem CrownNet.aux_set {a : Array SignType} {q : ℕ} {t : ℝ}
    (h : (a.getD q 0 = 1 → t ≤ 0) ∧ (a.getD q 0 = -1 → 0 ≤ t)) (i : ℕ) (s : SignType)
    (hs : i = q → (s = 1 → t ≤ 0) ∧ (s = -1 → 0 ≤ t)) : -- --- CONCL ---
    ((a.setIfInBounds i s).getD q 0 = 1 → t ≤ 0) ∧
      ((a.setIfInBounds i s).getD q 0 = -1 → 0 ≤ t) := by -- --- PROOF ---
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  rw [Array.getD_eq_getD_getElem?] at h
  split_ifs with h1 h2
  · exact hs h1
  · -- the array has no neuron `q`
    simp
  · exact h


-- =======================================  MAIN THEOREM  ======================================= --

theorem CrownNet.meets_split (F : CrownNet 𝕋 n k) (σ : List (Array SignType)) (j i : ℕ)
    {x : Vec ℝ n} (h : F.Meets σ x) : -- --- CONCL ---
    F.Meets (σ.modify j fun a => a.setIfInBounds i 1) x ∨
      F.Meets (σ.modify j fun a => a.setIfInBounds i (-1)) x := by -- --- PROOF ---
  induction F generalizing σ j with
  | nil => exact Or.inl trivial
  | linear W b rest ih => exact ih σ j h
  | split m rest ih => exact ih σ j h
  | act p l u sl bl su bu rest ih =>
    cases σ with
    | nil => exact Or.inl (by simpa using h)
    | cons a σ =>
      cases j with
      | zero =>
        -- this layer's neuron `i`, if it has one
        simp only [List.modify_zero_cons]
        by_cases hx : ∃ m, m.val = i ∧ 0 < x m
        · right
          obtain ⟨m, rfl, hm⟩ := hx
          exact ⟨fun q => CrownNet.aux_set (h.1 q) m.val (-1) fun e => ⟨by simp, fun _ => by
            rw [← Fin.ext e]
            exact hm.le⟩, h.2⟩
        · left
          push Not at hx
          exact ⟨fun q => CrownNet.aux_set (h.1 q) i 1 fun e =>
            ⟨fun _ => hx q e.symm, by simp⟩, h.2⟩
      | succ j =>
        simp only [List.modify_succ_cons]
        exact (ih σ j h.2).imp (fun h' => ⟨h.1, h'⟩) fun h' => ⟨h.1, h'⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
