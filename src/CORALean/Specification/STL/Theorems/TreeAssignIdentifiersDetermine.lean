module

public import CORALean.Specification.STL.Definitions.Tree
public import CORALean.Specification.STL.Operations.Basic
public import CORALean.Specification.STL.Operations.TreeAssignIdentifiersFrom
public import CORALean.Specification.STL.Theorems.ShiftShift

@[expose] public section

/-!
# The numbered parts decide the formula

Two traces on which every part `assignIdentifiers` numbers holds at the same times satisfy the
formula at the same times: nothing else of the trace is read, so the numbered parts serve as its
atomic propositions.

## Inputs
* `φ` – formula
* `ξ` – trace
* `ζ` – second trace

## Hypotheses
* `h` – every numbered part holds on both traces at the same times

## Conclusion
* the formula holds on both traces at the same times
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open scoped NNReal

variable {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A formula holds on both traces after the same delays. -/
private def STL.Tree.aux_Agree (ξ ζ : ℝ≥0 → Fin n → ℝ) (φ : STL.Tree ℝ≥0 ℝ n) : Prop :=
  ∀ t, φ.Satisfies (Time.shift ξ t) ↔ φ.Satisfies (Time.shift ζ t)

/-- An until witness reads its two operands at shifted traces only. -/
private theorem STL.Tree.aux_witness {a b : ℝ≥0} {P Q : (ℝ≥0 → Fin n → ℝ) → Prop}
    {ξ ζ : ℝ≥0 → Fin n → ℝ} (hP : ∀ t, P (Time.shift ξ t) ↔ P (Time.shift ζ t))
    (hQ : ∀ t, Q (Time.shift ξ t) ↔ Q (Time.shift ζ t)) (s : ℝ≥0) : -- --- CONCL ---
    STL.Tree.HasUntilWitness a b P Q (Time.shift ξ s)
      ↔ STL.Tree.HasUntilWitness a b P Q (Time.shift ζ s) := by -- --- PROOF ---
  unfold STL.Tree.HasUntilWitness
  simp only [Time.shift_shift]
  simp only [hP, hQ]

/-- The numbering keeps the parts it has and decides the formula by the new ones. -/
private theorem STL.Tree.aux_determine {ξ ζ : ℝ≥0 → Fin n → ℝ} (φ : STL.Tree ℝ≥0 ℝ n)
    (list : List (STL.Tree ℝ≥0 ℝ n))
    (h : ∀ ψ ∈ φ.assignIdentifiersFrom list, ψ.aux_Agree ξ ζ) : -- --- CONCL ---
    (∀ ψ ∈ list, ψ.aux_Agree ξ ζ) ∧ φ.aux_Agree ξ ζ := by -- --- PROOF ---
  -- a part appended to the list is the formula itself
  have leaf : ∀ χ : STL.Tree ℝ≥0 ℝ n, (∀ ψ ∈ list ++ [χ], ψ.aux_Agree ξ ζ) →
      (∀ ψ ∈ list, ψ.aux_Agree ξ ζ) ∧ χ.aux_Agree ξ ζ := fun χ hχ =>
    ⟨fun ψ hψ => hχ ψ (List.mem_append_left _ hψ), hχ χ (by simp)⟩
  induction φ generalizing list with
  | tt => exact leaf _ h
  | ff => exact leaf _ h
  | cmp op e₁ e₂ => exact leaf _ h
  | not φ ih =>
    rw [STL.Tree.assignIdentifiersFrom] at h
    split_ifs at h
    · obtain ⟨hl, hφ⟩ := ih list h leaf
      exact ⟨hl, fun t => not_congr (hφ t)⟩
    · exact leaf _ h
  -- `&` and `|`: one part, or the parts of both operands
  | and φ ψ ih₁ ih₂ =>
    rw [STL.Tree.assignIdentifiersFrom] at h
    split_ifs at h
    · have leaf' : ∀ (l : List (STL.Tree ℝ≥0 ℝ n)) (χ : STL.Tree ℝ≥0 ℝ n),
          (∀ ψ ∈ l ++ [χ], ψ.aux_Agree ξ ζ) → (∀ ψ ∈ l, ψ.aux_Agree ξ ζ) ∧ χ.aux_Agree ξ ζ :=
        fun l χ hχ => ⟨fun ψ hψ => hχ ψ (List.mem_append_left _ hψ), hχ χ (by simp)⟩
      obtain ⟨h₁, hψ⟩ := ih₂ _ h (leaf' _)
      obtain ⟨hl, hφ⟩ := ih₁ list h₁ leaf
      exact ⟨hl, fun t => and_congr (hφ t) (hψ t)⟩
    · exact leaf _ h
  | or φ ψ ih₁ ih₂ =>
    rw [STL.Tree.assignIdentifiersFrom] at h
    split_ifs at h
    · have leaf' : ∀ (l : List (STL.Tree ℝ≥0 ℝ n)) (χ : STL.Tree ℝ≥0 ℝ n),
          (∀ ψ ∈ l ++ [χ], ψ.aux_Agree ξ ζ) → (∀ ψ ∈ l, ψ.aux_Agree ξ ζ) ∧ χ.aux_Agree ξ ζ :=
        fun l χ hχ => ⟨fun ψ hψ => hχ ψ (List.mem_append_left _ hψ), hχ χ (by simp)⟩
      obtain ⟨h₁, hψ⟩ := ih₂ _ h (leaf' _)
      obtain ⟨hl, hφ⟩ := ih₁ list h₁ leaf
      exact ⟨hl, fun t => or_congr (hφ t) (hψ t)⟩
    · exact leaf _ h
  -- the temporal operators read their operands at later times
  | next a φ ih =>
    rw [STL.Tree.assignIdentifiersFrom] at h
    obtain ⟨hl, hφ⟩ := ih list h leaf
    refine ⟨hl, fun t => ?_⟩
    simp only [STL.Tree.Satisfies, Time.shift_shift]
    exact hφ _
  | «until» a b φ ψ ih₁ ih₂ =>
    rw [STL.Tree.assignIdentifiersFrom] at h
    have leaf' : ∀ (l : List (STL.Tree ℝ≥0 ℝ n)) (χ : STL.Tree ℝ≥0 ℝ n),
        (∀ ψ ∈ l ++ [χ], ψ.aux_Agree ξ ζ) → (∀ ψ ∈ l, ψ.aux_Agree ξ ζ) ∧ χ.aux_Agree ξ ζ :=
      fun l χ hχ => ⟨fun ψ hψ => hχ ψ (List.mem_append_left _ hψ), hχ χ (by simp)⟩
    obtain ⟨h₁, hψ⟩ := ih₂ _ h (leaf' _)
    obtain ⟨hl, hφ⟩ := ih₁ list h₁ leaf
    refine ⟨hl, fun t => ?_⟩
    simp only [STL.Tree.Satisfies]
    exact STL.Tree.aux_witness hφ hψ t
  -- release, finally and globally are untils of the negations or of `true`
  | release a b φ ψ ih₁ ih₂ =>
    rw [STL.Tree.assignIdentifiersFrom] at h
    have leaf' : ∀ (l : List (STL.Tree ℝ≥0 ℝ n)) (χ : STL.Tree ℝ≥0 ℝ n),
        (∀ ψ ∈ l ++ [χ], ψ.aux_Agree ξ ζ) → (∀ ψ ∈ l, ψ.aux_Agree ξ ζ) ∧ χ.aux_Agree ξ ζ :=
      fun l χ hχ => ⟨fun ψ hψ => hχ ψ (List.mem_append_left _ hψ), hχ χ (by simp)⟩
    obtain ⟨h₁, hψ⟩ := ih₂ _ h (leaf' _)
    obtain ⟨hl, hφ⟩ := ih₁ list h₁ leaf
    refine ⟨hl, fun t => ?_⟩
    simp only [STL.Tree.Satisfies]
    exact not_congr (STL.Tree.aux_witness (fun s => not_congr (hφ s))
      (fun s => not_congr (hψ s)) t)
  -- `finally` and `globally` search with `true` on the left
  | «finally» a b φ ih =>
    rw [STL.Tree.assignIdentifiersFrom] at h
    obtain ⟨hl, hφ⟩ := ih list h leaf
    refine ⟨hl, fun t => ?_⟩
    simp only [STL.Tree.Satisfies]
    exact STL.Tree.aux_witness (P := fun _ => True) (Q := φ.Satisfies) (fun _ => Iff.rfl) hφ t
  | globally a b φ ih =>
    rw [STL.Tree.assignIdentifiersFrom] at h
    obtain ⟨hl, hφ⟩ := ih list h leaf
    refine ⟨hl, fun t => ?_⟩
    simp only [STL.Tree.Satisfies]
    exact not_congr (STL.Tree.aux_witness (P := fun _ => True) (Q := fun ζ => ¬ φ.Satisfies ζ)
      (fun _ => Iff.rfl) (fun s => not_congr (hφ s)) t)


-- =======================================  MAIN THEOREM  ======================================= --

theorem STL.Tree.satisfies_iff_of_assignIdentifiers (φ : STL.Tree ℝ≥0 ℝ n)
    (ξ ζ : ℝ≥0 → Fin n → ℝ)
    (h : ∀ ψ ∈ φ.assignIdentifiers, ∀ t, ψ.Satisfies (Time.shift ξ t)
      ↔ ψ.Satisfies (Time.shift ζ t)) :
    ∀ t, φ.Satisfies (Time.shift ξ t) ↔ φ.Satisfies (Time.shift ζ t) :=
  (STL.Tree.aux_determine φ [] h).2

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
