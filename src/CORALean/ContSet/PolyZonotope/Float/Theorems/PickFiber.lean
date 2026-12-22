module

public import CORALean.ContSet.PolyZonotope.Float.Operations.Pick
public import CORALean.ContSet.PolyZonotope.Float.Theorems.MemFiberIff
public import CORALean.ContSet.PolyZonotope.Float.Theorems.Basic

@[expose] public section

/-!
# Picking generators keeps every fiber

If the index map is injective and the generators it leaves out are zero, a point at the factors
`a` keeps its value: the sum over the picked generators is the sum over all, the others adding
zero. Otherwise `pick` returns the set.

## Inputs
* `pZ` – polynomial zonotope
* `m` – number of generators picked
* `idx` – the generator behind each
* `a` – factor values
* `x` – point

## Hypotheses
* `hx` – the point is in the fiber of `pZ` at `a`

## Conclusion
* the point is in the fiber of the picked set at `a`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

/-- A point of the fiber of `pZ` at `a` is one of the fiber of the result at `a`. -/
theorem PolyZonotope.pick_fiber (pZ : PolyZonotope (Vec 𝕋 n)) (m : ℕ) (idx : Fin m → ℕ)
    {a : Fin pZ.p → ℝ} {x : Vec ℝ n} (hx : x ∈ pZ.fiber a) : -- --- CONCL ---
    x ∈ (pZ.pick m idx).fiber
      (fun k => a (Fin.cast (PolyZonotope.pick_p pZ m idx) k)) := by -- --- PROOF ---
  obtain ⟨β, hβ, e, he, hxe⟩ := (PolyZonotope.mem_fiber_iff _ _ _).mp hx
  -- for any set equal to the picked one, so that the case split does not sit under the cast
  suffices H : ∀ (Q : PolyZonotope (Vec 𝕋 n)) (hQ : Q.p = pZ.p), Q = pZ.pick m idx →
      x ∈ Q.fiber (fun k => a (Fin.cast hQ k)) from H _ (PolyZonotope.pick_p pZ m idx) rfl
  intro Q hQ hQe
  unfold PolyZonotope.pick at hQe
  split_ifs at hQe with hv
  swap
  · subst hQe
    exact hx
  subst hQe
  obtain ⟨hlt, hinj, hzero⟩ := hv
  -- the generators as `Fin pZ.h` indices
  set idx' : Fin m → Fin pZ.h := fun t => ⟨idx t, hlt t⟩ with hidx'
  have hinj' : Function.Injective idx' := fun s t hst => hinj (congrArg Fin.val hst)
  refine (PolyZonotope.mem_fiber_iff _ _ _).mpr ⟨β, hβ, e, he, ?_⟩
  rw [hxe]
  funext i
  repeat rw [PolyZonotope.nominal_point_eq]
  simp only [Pi.add_apply]
  congr 3
  -- the picked sum is the whole sum: the generators left out add zero
  show _ = ∑ t, toReal (pZ.G (idx' t) i) * Real.PolyZonotope.monomial pZ.E a (idx' t)
  rw [← Finset.sum_image (f := fun l => toReal (pZ.G l i) * Real.PolyZonotope.monomial pZ.E a l)
    (fun x _ y _ hxy => hinj' hxy)]
  refine (Finset.sum_subset (Finset.subset_univ _) fun l _ hl => ?_).symm
  have hl' : ¬ ∃ t, idx t = l.val := fun ⟨t, ht⟩ =>
    hl (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, Fin.ext ht⟩)
  obtain ⟨h1, h2⟩ := hzero l hl' i
  have : toReal (pZ.G l i) = 0 :=
    le_antisymm (by simpa [toReal_zero] using toReal_le_of_le h1)
      (by simpa [toReal_zero] using toReal_le_of_le h2)
  rw [this, zero_mul]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
