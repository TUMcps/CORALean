module

public import CORALean.NN.Operations.SetBasedNetCheckPoints
public import CORALean.Global.Float.FoldlDotUp

@[expose] public section

/-!
# What the check of candidates confirms

A point it returns lies in a case's box, up to binary32, and its float output in a polytope of that
case, at every sound dtype and for any network `Φ`.

## Inputs
* `Φ` – the network over floats
* `round32` – the rounding to binary32
* `lo` – the lower ends of the boxes
* `hi` – their upper ends
* `A` – rows of the unsafe polytopes
* `b` – offsets of the rows
* `pc` – the case of each polytope
* `m` – the points confirmed at most
* `pts` – the points

## Hypotheses
* none

## Conclusion
* the point returned is a counterexample of a case, for `Φ`
-/

-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n k P K : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- An entry of a vector built entry by entry. -/
private theorem SetBasedNet.aux_get_ofFn {α : Type} {m : ℕ} (f : Fin m → α) (j : Fin m) :
    (Vector.ofFn f).get j = f j := by
  rw [Vector.get]
  simp

/-- The confirm check of one point certifies what it returns. -/
private theorem SetBasedNet.aux_confirm (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : 𝕋 → 𝕋)
    (lo hi : List (Vec 𝕋 n)) (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ)
    (x : Vector 𝕋 n) (f : Vec 𝕋 n × Vec 𝕋 k)
    (h : SetBasedNet.step_confirm Φ round32 lo hi A b pc x = some f) : -- --- CONCL ---
    f.2 = Φ f.1 ∧ ∃ l u c, ((l, u), c) ∈ (lo.zip hi).zipIdx ∧
      (∀ i, toReal (round32 (l i)) ≤ toReal (f.1 i) ∧ toReal (f.1 i) ≤ toReal (round32 (u i))) ∧
      ∃ p, pc p = c ∧ ∀ r, ∑ j, toReal (A p r j) * toReal (f.2 j) ≤
        toReal (b p r) := by -- --- PROOF ---
  simp only [SetBasedNet.step_confirm] at h
  split_ifs at h with hits
  cases h
  obtain ⟨⟨⟨l, u⟩, c⟩, hmem, hc⟩ := List.any_eq_true.1 hits
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq,
    List.mem_finRange, true_and] at hc
  obtain ⟨hbox, p, hp, hrows⟩ := hc
  refine ⟨?_, l, u, c, hmem, fun i => ?_, p, hp, fun r => ?_⟩
  · funext j
    exact SetBasedNet.aux_get_ofFn _ j
  · obtain ⟨h1, h2⟩ := hbox i trivial
    exact ⟨toReal_le_of_le h1, toReal_le_of_le h2⟩
  · refine le_trans ?_ (toReal_le_of_le (hrows r trivial))
    refine le_of_eq_of_le ?_ (sum_mul_le_foldl_addUp_mulUp _ _)
    simp only [SetBasedNet.aux_get_ofFn]


-- =======================================  MAIN THEOREM  ======================================= --

theorem SetBasedNet.checkPoints_confirmed (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : 𝕋 → 𝕋)
    (lo hi : List (Vec 𝕋 n)) (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ)
    (m : ℕ) (pts : List (Vector 𝕋 n × ℕ)) : -- --- CONCL ---
    ∀ f ∈ SetBasedNet.checkPoints Φ round32 lo hi A b pc m pts,
      f.2 = Φ f.1 ∧ ∃ l u c, ((l, u), c) ∈ (lo.zip hi).zipIdx ∧
      (∀ i, toReal (round32 (l i)) ≤ toReal (f.1 i) ∧ toReal (f.1 i) ≤ toReal (round32 (u i))) ∧
      ∃ p, pc p = c ∧ ∀ r, ∑ j, toReal (A p r j) * toReal (f.2 j) ≤
        toReal (b p r) := by -- --- PROOF ---
  intro f h
  simp only [SetBasedNet.checkPoints, Option.mem_def] at h
  obtain ⟨⟨x, _⟩, -, hx⟩ := List.exists_of_findSome?_eq_some h
  exact SetBasedNet.aux_confirm Φ round32 lo hi A b pc x f hx

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
