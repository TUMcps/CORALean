module

public import CORALean.ContSet.Interval.Float.Theorems.MemPoint
public import CORALean.NN.Operations.NamedNetViolatesAt
public import CORALean.NN.Theorems.NamedNetEvaluateBoxEncloses

@[expose] public section

/-!
# A checked counterexample is one of the exact network

Where `NamedNet.violatesAt` holds, the point lies in the box of a case and the output of the
exact network at it, weights read as reals and activations the functions of their names, lies in an
unsafe polytope of that case: the property is violated, with no function of the caller between.

## Inputs
* `d` – reduction depth of the elementary functions
* `G` – the network
* `lo` – lower ends of the boxes, one per case
* `hi` – upper ends of the boxes
* `A` – rows of the unsafe polytopes
* `b` – offsets of the rows
* `pc` – the case of each polytope
* `x` – the point

## Hypotheses
* `h` – the check holds

## Conclusion
* `x` is in the box of a case, its exact output in a polytope of that case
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

omit [ToRat 𝕋] in
/-- A sum taken from the left, rounded up, is at least the sum of what its terms bound. -/
private theorem NamedNet.aux_foldl {ι : Type} (f : ι → 𝕋) (y : ι → ℝ)
    (hf : ∀ j, y j ≤ toReal (f j)) (l : List ι) (s : 𝕋) : -- --- CONCL ---
    toReal s + (l.map y).sum ≤ toReal (l.foldl (fun s j => addUp s (f j)) s) := by -- --- PROOF ---
  induction l generalizing s with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons, List.sum_cons, List.foldl_cons]
    refine le_trans ?_ (ih _)
    linarith [hf j, add_le_addUp s (f j)]


-- =======================================  MAIN THEOREM  ======================================= --

theorem NamedNet.violatesAt_sound (d : ℕ) (G : NamedNet 𝕋 [n] k)
    (lo hi : List (Vec 𝕋 n)) (A : Fin P → Mat 𝕋 K k)
    (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ) (x : Vec 𝕋 n)
    (h : G.violatesAt d lo hi A b pc x = true) : -- --- CONCL ---
    ∃ l u c, ((l, u), c) ∈ (lo.zip hi).zipIdx ∧
      (∀ i, toReal (l i) ≤ toReal (x i) ∧ toReal (x i) ≤ toReal (u i)) ∧
      ∃ p, pc p = c ∧ ∀ r, ∑ j, toReal (A p r j) *
        G.network.eval (GraphEnv.cons (toRealVec x) fun p => p.elim0) j ≤ toReal
            (b p r) := by -- --- PROOF ---
  unfold NamedNet.violatesAt at h
  split at h
  · cases h
  rename_i Y hY
  have hm := NamedNet.evaluateBox_encloses d G (Interval.point x)
    (x := toRealVec x) (Interval.mem_point (β := Vec ℝ n) x) Y hY
  dsimp only at h
  rw [Interval.materialise_eq] at h
  -- the case and the polytope that the check found
  obtain ⟨⟨⟨l, u⟩, c⟩, hmem, hc⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq,
    List.mem_finRange, true_and] at hc
  obtain ⟨hbox, p, hp, hrows⟩ := hc
  refine ⟨l, u, c, hmem, fun i => ?_, p, hp, fun r => ?_⟩
  · obtain ⟨h1, h2⟩ := hbox i trivial
    exact ⟨toReal_le_of_le h1, toReal_le_of_le h2⟩
  · refine le_trans ?_ (toReal_le_of_le (hrows r trivial))
    have hj := fun j => (Interval.mul_between_corners (le_refl (toReal (A p r j))) le_rfl
      (hm j).1 (hm j).2).2
    have hs := NamedNet.aux_foldl _ _ hj (List.finRange _) zero
    rw [toReal_zero, zero_add, ← Fin.sum_univ_def] at hs
    exact hs

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
