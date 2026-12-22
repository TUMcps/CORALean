module

public import CORALean.ContDynamics.LinearSys.Operations.VerifyZonoToZonotope
public import CORALean.ContDynamics.LinearSys.Definitions.Basic
public import CORALean.ContSet.Zonotope.Float.Theorems.MemNominalSet

@[expose] public section

/-!
# `LinearSys.VerifyZono.zonotope` holds the set

## Inputs
* `Z` – set of the proven linear reach

## Hypotheses
* none

## Conclusion
* every point of the set lies in the zonotope
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {q : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A point of the generator set as one sum over the list. -/
private theorem aux_genSet (G : List (Vec ℝ q)) {y : Vec ℝ q}
    (hy : y ∈ LinearSys.verifyZonoGenSet G) : -- --- CONCL ---
    ∃ β : Fin G.length → ℝ, (∀ j, |β j| ≤ 1) ∧
      ∀ i, y i = ∑ j : Fin G.length, G[j] i * β j := by -- --- PROOF ---
  induction G generalizing y with
  | nil =>
    have h0 : y = 0 := hy
    exact ⟨fun j => j.elim0, fun j => j.elim0, fun i => by simp [h0]⟩
  | cons g G ih =>
    obtain ⟨b, hb, z, hz, rfl⟩ := hy
    obtain ⟨β, hβ, he⟩ := ih hz
    refine ⟨Fin.cons b β, fun j => ?_, fun i => ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) j
      · simpa using hb
      · simpa using hβ j
    · rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, he i]
      show _ = ∑ j : Fin (G.length + 1), (g :: G)[j] i * (Fin.cons b β : Fin (G.length + 1) → ℝ) j
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.getElem_fin, Fin.val_zero, Fin.val_succ,
        List.getElem_cons_zero, List.getElem_cons_succ]
      rw [mul_comm]


-- =======================================  MAIN THEOREM  ======================================= --

/-- The set lies in its zonotope. -/
theorem LinearSys.VerifyZono.zonotope_contains (Z : LinearSys.VerifyZono 𝕋 q) : -- --- CONCL ---
    Z.toSet ⊆ Z.zonotope.toSet := by -- --- PROOF ---
  rintro _ ⟨y, hy, e, he, rfl⟩
  obtain ⟨β, hβ, hsum⟩ := aux_genSet _ hy
  refine ⟨toRealVec Z.c + y, Zonotope.mem_nominalSet_iff.mpr
    ⟨fun j => β ⟨j.1, by have := j.2; simpa [LinearSys.VerifyZono.zonotope] using this⟩,
      fun j => hβ _, fun i => ?_⟩, e, fun i => ?_, rfl⟩
  · rw [Pi.add_apply, hsum i]
    show toReal (Z.c i) + _ = toReal (Z.c i) + _
    congr 1
    refine Fintype.sum_equiv (finCongr (by simp [LinearSys.VerifyZono.zonotope])) _ _ fun j => ?_
    simp only [Fin.getElem_fin, List.getElem_map, toRealVec]
    rfl
  · have := abs_le.mp (he i)
    exact ⟨by show toReal (FloatOps.neg (Z.r i)) ≤ e i; rw [toReal_neg]; exact this.1, this.2⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
