module

public import CORALean.ContSet.ConPolyZono.Float.Operations.DropZeroGens
public import CORALean.ContSet.ConPolyZono.Float.Theorems.MemNominalSet

@[expose] public section

/-!
# `ConPolyZono.dropZeroGens` encloses the set

A generator all of whose entries are stored as zero adds nothing to any point, so the sums over the
kept generators are the sums over all. The factors and the constraints stay.

## Inputs
* `cPZ` – constrained polynomial zonotope

## Hypotheses
* none

## Conclusion
* the set is contained in the one without zero generators
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic InflatedContSet

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A sum over the entries that pass a test is the sum over all, if the others are zero. -/
private theorem aux_sum_filter {h : ℕ} (p : Fin h → Bool) (f : Fin h → ℝ)
    (hf : ∀ l, p l = false → f l = 0) : -- --- CONCL ---
    ∑ t : Fin ((List.finRange h).filter p).length, f ((List.finRange h).filter p)[t.val]
      = ∑ l, f l := by -- --- PROOF ---
  -- as list sums: the dropped entries add zero
  have hL : ∀ L : List (Fin h), ((L.filter p).map f).sum = (L.map f).sum := fun L => by
    induction L with
    | nil => rfl
    | cons x L ih => cases hp : p x <;> simp [hp, ih, hf x]
  rw [Fin.sum_univ_def f, ← hL, ← List.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map _ f)


-- =======================================  MAIN THEOREM  ======================================= --

theorem ConPolyZono.dropZeroGens_outer (cPZ : ConPolyZono 𝕋 (Vec 𝕋 n)) : -- --- CONCL ---
    (cPZ.toSet : Set (Vec ℝ n)) ⊆ cPZ.dropZeroGens.toSet := by -- --- PROOF ---
  rintro _ ⟨z, hz, e, he, rfl⟩
  obtain ⟨a, β, ha, hβ, hc, hz⟩ := ConPolyZono.mem_nominalSet_iff.mp hz
  -- a column that is left out reads as zero
  have hzero : ∀ {h : ℕ} (G : Fin h → Vec 𝕋 n) (l : Fin h),
      (!(List.finRange n).all fun i => le (G l i) zero && le zero (G l i)) = false →
      ∀ i, toReal (G l i) = 0 := fun G l hg i => by
    have h' : ((List.finRange n).all fun i => le (G l i) zero && le zero (G l i)) = true := by
      simpa only [Bool.not_eq_false'] using hg
    have h := List.all_eq_true.1 h' i (List.mem_finRange i)
    rw [Bool.and_eq_true] at h
    exact le_antisymm (by simpa [toReal_zero] using toReal_le_of_le h.1)
      (by simpa [toReal_zero] using toReal_le_of_le h.2)
  -- the same factors, the coefficients of the kept independent generators
  refine ⟨z, ConPolyZono.mem_nominalSet_iff.mpr ⟨a,
    fun j => β ((ConPolyZono.step_nonzeroCols cPZ.GI)[j.val]'j.isLt), ha, fun j => hβ _, hc,
    fun i => ?_⟩, e, he, rfl⟩
  rw [hz i]
  congr 1
  · congr 1
    exact (aux_sum_filter _ (fun l => toReal (cPZ.G l i) * Real.PolyZonotope.monomial cPZ.E a l)
      fun l hl => by rw [hzero cPZ.G l hl i, zero_mul]).symm
  · exact (aux_sum_filter _ (fun j => toReal (cPZ.GI j i) * β j)
      fun j hj => by rw [hzero cPZ.GI j hj i, zero_mul]).symm

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
