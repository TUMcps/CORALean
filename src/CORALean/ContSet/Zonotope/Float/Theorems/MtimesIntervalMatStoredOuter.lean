module

public import CORALean.ContSet.Interval.Float.Theorems.MemPoint
public import CORALean.ContSet.Interval.Float.Theorems.MtimesIntervalMatOuter
public import CORALean.ContSet.Zonotope.Float.Operations.MtimesIntervalMatStored
public import CORALean.ContSet.Zonotope.Float.Theorems.OfEntryBoundsOuter

@[expose] public section

/-!
# `Zonotope.mtimesIntervalMatStored` holds every product

For `x = c + G β + e` and `A` in the interval matrix, `A x = A c + (A G) β + A e`: the center and
the generators lie between their ends and `A e` in the product of the matrix with the error box, so
`Zonotope.ofEntryBounds_outer` holds the sum.

## Inputs
* `IM` – interval matrix
* `Z` – zonotope
* `A` – matrix
* `x` – point

## Hypotheses
* `hA` – the matrix lies in the interval matrix
* `hx` – the point lies in the zonotope

## Conclusion
* the product lies in the computed zonotope
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {m n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Zonotope.mtimesIntervalMatStored_outer (IM : Interval (Mat 𝕋 m n)) (Z : Zonotope (Vec 𝕋 n))
    {A : Mat ℝ m n} (hA : A ∈ IM.toSet) {x : Vec ℝ n} (hx : x ∈ Z.toSet) : -- --- CONCL ---
    A *ᵥ x ∈ (Z.mtimesIntervalMatStored IM).toSet := by -- --- PROOF ---
  obtain ⟨_, ⟨β, hβ, rfl⟩, e, he, rfl⟩ := hx
  -- a product with a point or with the error box lies in the interval product
  have hmem : ∀ {I : Interval (Vec 𝕋 n)} {v : Vec ℝ n}, v ∈ I.toSet →
      A *ᵥ v ∈ (Interval.mtimesIntervalMat IM I).toSet := fun hv =>
    Interval.mtimesIntervalMat_outer _ _ (Set.mem_iUnion₂.mpr ⟨A, hA, _, hv, rfl⟩)
  refine Zonotope.ofEntryBounds_outer
    ⟨Z.h, A *ᵥ toRealVec Z.c, fun l => A *ᵥ toRealVec (Z.G l)⟩ _
    (hmem (Interval.mem_point Z.c)) (fun i l => hmem (Interval.mem_point (Z.G l)) i)
    ⟨_, ⟨β, hβ, rfl⟩, _, hmem he, ?_⟩
  -- `A (c + G β + e)`, term by term
  show _ + _ = A *ᵥ (_ + _)
  rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul]
  rfl

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
