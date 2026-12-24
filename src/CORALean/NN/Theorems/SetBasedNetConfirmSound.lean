module

public import CORALean.Global.Float.FoldlDotUp
public import CORALean.NN.Operations.SetBasedNetConfirm

@[expose] public section

/-!
# What the confirm check certifies

The point reported lies in the box of a case itself, not only up to binary32, and its float output
in a polytope of that case, at every sound dtype, for any network `Φ` and any roundings.

## Inputs
* `Φ` – the network over floats
* `round32` – the roundings to binary32
* `lo` – the lower ends of the boxes, one per case
* `hi` – their upper ends
* `A` – rows of the unsafe polytopes
* `b` – offsets of the rows
* `pc` – the case of each polytope
* `x` – the point

## Hypotheses
* none

## Conclusion
* every `f` it returns is a counterexample of a case, for `Φ`
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n k P : ℕ} {K : Fin P → ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem SetBasedNet.confirm_sound (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : SetBasedNet.Round32 𝕋)
    (lo hi : List (Vec 𝕋 n)) (A : (p : Fin P) → Mat 𝕋 (K p) k)
    (b : (p : Fin P) → Vec 𝕋 (K p)) (pc : Fin P → ℕ)
    (x : Vector 𝕋 n) : -- --- CONCL ---
    ∀ f ∈ SetBasedNet.confirm Φ round32 lo hi A b pc x,
      f.2 = Φ f.1 ∧ ∃ l u c, ((l, u), c) ∈ (lo.zip hi).zipIdx ∧
      (∀ i, toReal (l i) ≤ toReal (f.1 i) ∧ toReal (f.1 i) ≤ toReal (u i)) ∧
      ∃ p, pc p = c ∧ ∀ r, ∑ j, toReal (A p r j) * toReal (f.2 j) ≤
        toReal (b p r) := by -- --- PROOF ---
  intro f h
  have hget : ∀ {m : ℕ} (g : Fin m → 𝕋) (j : Fin m), (Vector.ofFn g).get j = g j := by
    intro m g j
    rw [Vector.get]
    simp
  obtain ⟨⟨⟨l, u⟩, c⟩, hmem, hc⟩ := List.exists_of_findSome?_eq_some h
  simp only [SetBasedNet.step_confirmCase] at hc
  split_ifs at hc with _ hits
  cases hc
  -- the two tests of the point moved
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq,
    List.mem_finRange, true_and] at hits
  obtain ⟨hbox, p, hp, hrows⟩ := hits
  refine ⟨?_, l, u, c, hmem, fun i => ?_, p, hp, fun r => ?_⟩
  · funext j
    exact hget _ j
  · obtain ⟨h1, h2⟩ := hbox i trivial
    exact ⟨toReal_le_of_le h1, toReal_le_of_le h2⟩
  · refine le_trans ?_ (toReal_le_of_le (hrows r trivial))
    refine le_of_eq_of_le ?_ (sum_mul_le_foldl_addUp_mulUp _ _)
    simp only [hget]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
