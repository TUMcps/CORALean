module

public import CORALean.NN.Definitions.SetBasedNetHoldsOnBoxes
public import CORALean.NN.Operations.NamedNetCombineVerdicts
public import CORALean.NN.Theorems.NamedNetViolatesAtSound

@[expose] public section

/-!
# The verdict of a verification is that of a sound step

If every step that answers `verified` has proven the claim on the boxes, a verdict `verified` proves
it, whatever the other steps answer. A verdict `falsified` needs no claim of any step: its point
lies in the box of a case and the output of the exact network there lies in a polytope of that case.

## Inputs
* `d` – reduction depth of the elementary functions
* `G` – the network
* `near` – the rounding of the points to binary32, any function
* `lo` – lower ends of the boxes, one per case
* `hi` – upper ends of the boxes
* `A` – rows of the unsafe polytopes
* `b` – offsets of the rows
* `pc` – the case of each polytope
* `steps` – the answers of the steps, in their order
* `Q` – what to hold of a case and an input

## Hypotheses
* `hs` – a step that answers `verified` has proven the claim

## Conclusion
* `verified` proves the claim, the point of `falsified` is in the box of a case, its exact output in
  a polytope of that case
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n k K P : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A point that the check accepts is a counterexample of the exact network. -/
private theorem NamedNet.aux_confirm (d : ℕ) (G : NamedNet 𝕋 [n] k) (near : 𝕋 → 𝕋)
    (lo hi : List (Vec 𝕋 n)) (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ)
    (x y : Vec 𝕋 n) (h : G.step_confirm d near lo hi A b pc x = some y) : -- --- CONCL ---
    ∃ l u c, ((l, u), c) ∈ (lo.zip hi).zipIdx ∧
      (∀ i, toReal (l i) ≤ toReal (y i) ∧ toReal (y i) ≤ toReal (u i)) ∧
      ∃ p, pc p = c ∧ ∀ r, ∑ j, toReal (A p r j) *
        G.network.eval (GraphEnv.cons (toRealVec y) fun p => p.elim0) j ≤ toReal
            (b p r) := by -- --- PROOF ---
  obtain ⟨⟨⟨l, u⟩, c⟩, hmem, hc⟩ := List.exists_of_findSome?_eq_some h
  dsimp only at hc
  split at hc
  · rename_i hv
    cases hc
    obtain ⟨l', u', c', hm, hbox, p, hp, hrows⟩ :=
      NamedNet.violatesAt_sound d G [l] [u] A b _ _ (Bool.and_eq_true_iff.1 hv).2
    -- the one case of the check is the case `c` of the property
    simp only [List.zip_cons_cons, List.zip_nil_right, List.zipIdx_cons, List.zipIdx_nil,
      List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hm
    refine ⟨_, _, c, hmem, hbox, p, ?_, hrows⟩
    by_contra hne
    simp [hne] at hp
  · cases hc


-- =======================================  MAIN THEOREM  ======================================= --

theorem NamedNet.combineVerdicts_sound (d : ℕ) (G : NamedNet 𝕋 [n] k) (near : 𝕋 → 𝕋)
    (lo hi : List (Vec 𝕋 n)) (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ)
    (steps : List (CrownBab.Verdict (Vec 𝕋 n))) {Q : ℕ → Vec ℝ n → Prop}
    (hs : .verified ∈ steps → SetBasedNet.HoldsOnBoxes lo hi Q) : -- --- CONCL ---
    (G.combineVerdicts d near lo hi A b pc steps = .verified → SetBasedNet.HoldsOnBoxes lo hi Q) ∧
    ∀ x, G.combineVerdicts d near lo hi A b pc steps = .falsified x →
      ∃ l u c, ((l, u), c) ∈ (lo.zip hi).zipIdx ∧
        (∀ i, toReal (l i) ≤ toReal (x i) ∧ toReal (x i) ≤ toReal (u i)) ∧
        ∃ p, pc p = c ∧ ∀ r, ∑ j, toReal (A p r j) *
          G.network.eval (GraphEnv.cons (toRealVec x) fun p => p.elim0) j ≤ toReal
              (b p r) := by -- --- PROOF ---
  induction steps with
  | nil =>
    exact ⟨fun h => by simp [combineVerdicts] at h, fun x h => by simp [combineVerdicts] at h⟩
  | cons s steps ih =>
    have ih := ih fun h => hs (List.mem_cons_of_mem _ h)
    cases s with
    | verified => exact ⟨fun _ => hs List.mem_cons_self, fun x h => by simp [combineVerdicts] at h⟩
    | unknown => simpa only [combineVerdicts] using ih
    | falsified y =>
      rw [combineVerdicts]
      split
      · rename_i z hz
        refine ⟨fun h => by simp at h, fun x h => ?_⟩
        obtain rfl : z = x := by simpa using h
        exact NamedNet.aux_confirm d G near lo hi A b pc y z hz
      · exact ih

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
