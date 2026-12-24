module

public import CORALean.ContSet.Conversion.Float.Theorems.ZonotopeIntervalContains
public import CORALean.ContSet.Interval.Float.Theorems.Basic
public import CORALean.ContSet.Interval.Float.Theorems.MtimesIntervalMatOuter
public import CORALean.ContSet.Zonotope.Float.Operations.MtimesNear
public import CORALean.ContSet.Zonotope.Float.Theorems.Basic
public import CORALean.ContSet.Zonotope.Float.Theorems.MemOfError
public import CORALean.ContSet.Zonotope.Float.Theorems.MtimesOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.PlusOuter

@[expose] public section

/-!
# The image under a matrix known up to an interval: outer enclosure

`A x = M x + (A - M) x` for every matrix `A` of the interval `IM`: the first part lies in `M Z`,
the second in the box of the difference. The stored matrix `M` is arbitrary.

## Inputs
* `M` – stored matrix
* `IM` – interval matrix
* `Z` – zonotope
* `A` – exact matrix
* `x` – point

## Hypotheses
* `hA` – matrix in the interval
* `hx` – point in the zonotope

## Conclusion
* image of the point in the enclosure
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic Matrix

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {m n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Zonotope.mtimesNear_outer (M : Mat 𝕋 m n)
    {IM : Interval (Mat 𝕋 m n)} {Z : Zonotope (Vec 𝕋 n)} {A : Mat ℝ m n} (hA : A ∈ IM.toSet)
    {x : Vec ℝ n} (hx : x ∈ Z.toSet) : -- --- CONCL ---
    A *ᵥ x ∈ (Zonotope.mtimesNear M IM Z).toSet := by -- --- PROOF ---
  have hd : A - toRealMat M ∈ (⟨fun i j => subDown (IM.inf i j) (M i j),
      fun i j => subUp (IM.sup i j) (M i j)⟩ : Interval (Mat 𝕋 m n)).toSet := by
    refine Interval.mem_mat_iff.2 fun i j => ?_
    obtain ⟨h1, h2⟩ := Interval.mem_mat_iff.1 hA i j
    have := subDown_le_sub (IM.inf i j) (M i j)
    have := sub_le_subUp (IM.sup i j) (M i j)
    simp only [Matrix.sub_apply, toRealMat]
    constructor <;> linarith
  have e : A *ᵥ x = toRealMat M *ᵥ x + (A - toRealMat M) *ᵥ x := by
    rw [Matrix.sub_mulVec]; abel
  rw [Zonotope.mtimesNear, Zonotope.materialise_eq, Interval.materialiseMat_eq, e]
  refine Zonotope.plus_outer _ _ (Set.add_mem_add (Zonotope.mtimes_outer M Z ⟨x, hx, rfl⟩)
    (Zonotope.mem_ofError (Interval.mtimesIntervalMat_outer _ _
      (Set.mem_biUnion hd ⟨x, Zonotope.interval_contains Z hx, rfl⟩))))

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
