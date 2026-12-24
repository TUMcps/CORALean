module

public import CORALean.NN.Operations.SetBasedNetCheckPoints
public import CORALean.NN.Theorems.SetBasedNetConfirmSound

@[expose] public section

/-!
# What the check of candidates confirms

A point it returns lies in a case's box and its float output in a polytope of that
case, at every sound dtype and for any network `Φ`.

## Inputs
* `Φ` – the network over floats
* `round32` – the roundings to binary32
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

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n k P : ℕ} {K : Fin P → ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem SetBasedNet.checkPoints_confirmed (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : SetBasedNet.Round32 𝕋)
    (lo hi : List (Vec 𝕋 n)) (A : (p : Fin P) → Mat 𝕋 (K p) k)
    (b : (p : Fin P) → Vec 𝕋 (K p)) (pc : Fin P → ℕ)
    (m : ℕ) (pts : List (Vector 𝕋 n × ℕ)) : -- --- CONCL ---
    ∀ f ∈ SetBasedNet.checkPoints Φ round32 lo hi A b pc m pts,
      f.2 = Φ f.1 ∧ ∃ l u c, ((l, u), c) ∈ (lo.zip hi).zipIdx ∧
      (∀ i, toReal (l i) ≤ toReal (f.1 i) ∧ toReal (f.1 i) ≤ toReal (u i)) ∧
      ∃ p, pc p = c ∧ ∀ r, ∑ j, toReal (A p r j) * toReal (f.2 j) ≤
        toReal (b p r) := by -- --- PROOF ---
  intro f h
  simp only [SetBasedNet.checkPoints, Option.mem_def] at h
  obtain ⟨⟨x, _⟩, -, hx⟩ := List.exists_of_findSome?_eq_some h
  exact SetBasedNet.confirm_sound Φ round32 lo hi A b pc x f hx

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
