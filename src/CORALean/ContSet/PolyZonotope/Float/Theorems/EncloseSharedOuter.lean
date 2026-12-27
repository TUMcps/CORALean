module

public import CORALean.ContSet.PolyZonotope.Float.Theorems.EncloseSharedFiber
public import CORALean.ContSet.PolyZonotope.Float.Theorems.MemToSetIffFiber

@[expose] public section

/-!
# `enclose` on shared factors encloses both sets

The combined points at one value of the shared factors lie in it (`encloseShared_fiber`); a point of
one set is the combination with any point of the other at its factors, by the weight one or zero.

## Inputs
* `A` – first polynomial zonotope
* `B` – second polynomial zonotope

## Hypotheses
* `hp` – both have the same number of factors
* `hh` – both have the same number of dependent generators
* `hE` – both have the same exponent matrix
* `hA` – the error box of `A` is not empty
* `hB` – the error box of `B` is not empty

## Conclusion
* the union of the two sets is contained in `encloseShared`
-/

-- Authors:       Claude Sonnet 5.5
-- Written:       13-November-2026
-- Last update:   27-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Pointwise FloatOps SoundFloatArithmetic InflatedContSet

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

/-- The enclosure holds both sets, and the points of the two on one value of the shared factors
combined by any `lam`. -/
theorem PolyZonotope.encloseShared_outer (A B : PolyZonotope (Vec 𝕋 n)) (hp : B.p = A.p)
    (hh : B.h = A.h) (hE : HEq B.E A.E) (hA : A.I_error.toSet.Nonempty)
    (hB : B.I_error.toSet.Nonempty) : -- --- CONCL ---
    A.toSet ∪ B.toSet ⊆ (A.encloseShared B hh).toSet ∧
    ∀ {a : Fin A.p → ℝ}, (∀ k, |a k| ≤ 1) → ∀ {x y : Vec ℝ n}, x ∈ A.fiber a →
      y ∈ B.fiber (fun k => a (Fin.cast hp k)) → ∀ {lam : ℝ}, lam ∈ Set.Icc (0 : ℝ) 1 →
        lam • x + (1 - lam) • y ∈ (A.encloseShared B hh).toSet := by -- --- PROOF ---
  -- the combined points, with the new factor at `2 lam - 1`
  have key : ∀ {a : Fin A.p → ℝ}, (∀ k, |a k| ≤ 1) → ∀ {x y : Vec ℝ n}, x ∈ A.fiber a →
      y ∈ B.fiber (fun k => a (Fin.cast hp k)) → ∀ {lam : ℝ}, lam ∈ Set.Icc (0 : ℝ) 1 →
        lam • x + (1 - lam) • y ∈ (A.encloseShared B hh).toSet := by
    intro a ha x y hx hy lam hlam
    refine (PolyZonotope.mem_toSet_iff_fiber _ _).mpr
      ⟨_, fun k => ?_, PolyZonotope.encloseShared_fiber A B hp hh hE ha hx hy hlam⟩
    refine Fin.lastCases ?_ (fun k' => ?_) k
    · simpa using abs_le.mpr ⟨by linarith [hlam.1], by linarith [hlam.2]⟩
    · simpa using ha k'
  refine ⟨?_, key⟩
  rintro x (hx | hx)
  · -- the first set: any point of the second at the same factors, by the weight 1
    obtain ⟨a, ha, hx⟩ := (PolyZonotope.mem_toSet_iff_fiber _ _).mp hx
    obtain ⟨e, he⟩ := hB
    simpa using key ha hx ⟨fun _ => 0, fun _ => by simp, e, he, rfl⟩ ⟨zero_le_one, le_refl (1 : ℝ)⟩
  · -- the second set, by the weight 0
    obtain ⟨a, ha, hx⟩ := (PolyZonotope.mem_toSet_iff_fiber _ _).mp hx
    obtain ⟨e, he⟩ := hA
    simpa using key (a := fun k => a (Fin.cast hp.symm k)) (fun k => ha _)
      ⟨fun _ => 0, fun _ => by simp, e, he, rfl⟩ hx ⟨le_refl (0 : ℝ), zero_le_one⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
