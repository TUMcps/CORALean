module

public import CORALean.ContSet.HPolytope.Float.Operations.RepresentsaConHyperplane
public import CORALean.ContSet.HPolytope.Float.Theorems.ErrFreeOfIsErrFree
public import CORALean.ContSet.HPolytope.Float.Theorems.MemToSet

@[expose] public section

/-!
# The test for a constrained hyperplane is sound

`true` proves that the set is a hyperplane, of a nonzero normal, met with the inequality rows of
the polytope.

## Inputs
* `P` – polytope

## Hypotheses
* `h` – the test passes

## Conclusion
* hyperplane met with the inequalities
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem HPolytope.representsaConHyperplane_sound {P : HPolytope 𝕋 (Vec 𝕋 n)}
    (h : P.representsaConHyperplane = true) : -- --- CONCL ---
    ∃ (a : Vec ℝ n) (b : ℝ), a ≠ 0 ∧
      P.toSet = {x : Vec ℝ n | a ⬝ᵥ x = b ∧ ∀ i, (toRealMat P.A *ᵥ x) i
        ≤ toReal (P.b i)} := by -- --- PROOF ---
  have nz : ∀ {a : Vec 𝕋 n}, (∃ k, ltStrict FloatOps.zero (a k) = true ∨ ltStrict
      (a k) FloatOps.zero = true) →
      toRealVec a ≠ 0 := by
    rintro a ⟨k, hk⟩ h0
    have h1 : toReal (a k) = 0 := congrFun h0 k
    rcases hk with hk | hk <;> have := toReal_lt_of_ltStrict hk <;> rw [toReal_zero] at this <;>
      linarith
  have eq : ∀ {a b : 𝕋}, le a b = true ∧ le b a = true → toReal a = toReal b := fun h =>
    le_antisymm (toReal_le_of_le h.1) (toReal_le_of_le h.2)
  simp only [HPolytope.representsaConHyperplane, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    List.any_eq_true, List.all_eq_true, List.mem_finRange, true_and, true_implies] at h
  obtain ⟨hf, ⟨h1, ha⟩ | ⟨h0, i, ha, j, hb, hj⟩⟩ := h
  · -- the only equality row is the hyperplane
    let i : Fin P.me := ⟨0, by omega⟩
    refine ⟨toRealVec (P.Ae i), toReal (P.be i), nz (ha i), Set.ext fun x => ?_⟩
    rw [HPolytope.mem_toSet_iff (HPolytope.errFree_of_isErrFree hf)]
    refine ⟨fun hx => ⟨hx.2 i, hx.1⟩, fun hx => ⟨hx.2, fun k => ?_⟩⟩
    obtain rfl : k = i := Fin.ext (by omega)
    exact hx.1
  · -- the row `i` bounds from above, its opposite `j` from below
    refine ⟨toRealVec (P.A i), toReal (P.b i), nz ha, Set.ext fun x => ?_⟩
    rw [HPolytope.mem_toSet_iff (HPolytope.errFree_of_isErrFree hf)]
    have hr : (toRealMat P.A *ᵥ x) j = -(toRealVec (P.A i) ⬝ᵥ x) := by
      simp only [Matrix.mulVec, dotProduct, toRealMat, toRealVec, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ => by rw [eq (hj k), toReal_neg]; ring
    refine ⟨fun hx => ⟨le_antisymm (hx.1 i) ?_, hx.1⟩, fun hx => ⟨hx.2, fun k => ?_⟩⟩
    · have := hx.1 j
      rw [hr, eq hb, toReal_neg] at this
      linarith
    · exact absurd k.isLt (by omega)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
