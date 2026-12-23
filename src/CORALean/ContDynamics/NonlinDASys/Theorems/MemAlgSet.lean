module

public import CORALean.ContDynamics.NonlinDASys.Operations.AlgSet
public import CORALean.ContSet.Conversion.Float.Theorems.IntervalZonotopeContains
public import CORALean.ContSet.Interval.Float.Theorems.MemPoint

@[expose] public section

/-!
# `algSet` holds the algebraic variables of the states

`y = y✱ - S (x - x✱) + w` with `w ∈ W`, and each of the sums and the map only enlarge.

## Inputs
* `rel` – relation of the algebraic variables
* `x` – state
* `y` – algebraic variables
* `R` – zonotope of the states

## Hypotheses
* `h` – the pair is in the relation
* `hx` – the state is in the zonotope

## Conclusion
* the algebraic variables are in the relation's set of the zonotope
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float SoundFloatArithmetic Matrix

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n p : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A stored point is in the zonotope of its point box. -/
private theorem aux_point {k : ℕ} (v : Vec 𝕋 k) :
    toRealVec v ∈ (Interval.point v).zonotope.toSet :=
  Interval.zonotope_contains _ (Interval.mem_point (α := Vec 𝕋 k) v)


-- =======================================  MAIN THEOREM  ======================================= --

/-- The algebraic variables of a state in `R` that are in the relation are in its algebraic set. -/
theorem NonlinDASys.AlgRelation.Holds.mem_algSet {rel : NonlinDASys.AlgRelation 𝕋 n p}
    {x : Vec ℝ n} {y : Vec ℝ p} (h : rel.Holds x y) {R : Zonotope (Vec 𝕋 n)}
    (hx : x ∈ R.toSet) : -- --- CONCL ---
    y ∈ (rel.algSet R).toSet := by -- --- PROOF ---
  -- the affine image of the state, then the deviation
  have hs : x + toRealVec (-rel.xs) ∈ (R ⊞ (Interval.point (-rel.xs)).zonotope).toSet :=
    Plus.plus_outer R _ (Set.add_mem_add hx (aux_point _))
  have hm : toRealMat (-rel.S) *ᵥ (x + toRealVec (-rel.xs)) ∈
      (Mtimes.mtimes (𝕄 := Mat 𝕋) (ContSet := 𝒵[𝕋]) (-rel.S)
        (R ⊞ (Interval.point (-rel.xs)).zonotope)).toSet :=
    Mtimes.mtimes_outer (𝕄 := Mat 𝕋) (ContSet := 𝒵[𝕋]) (-rel.S) _
      (Set.mem_biUnion rfl (Set.mem_image_of_mem _ hs))
  -- the point, the image and the deviation, added
  have h₁ := Plus.plus_outer (Interval.point rel.ys).zonotope _
    (Set.add_mem_add (aux_point rel.ys) hm)
  have h₂ := Plus.plus_outer _ rel.W.zonotope
    (Set.add_mem_add h₁ (Interval.zonotope_contains _ h))
  have hy : toRealVec rel.ys + toRealMat (-rel.S) *ᵥ (x + toRealVec (-rel.xs)) +
      (y - toRealVec rel.ys + toRealMat rel.S *ᵥ (x - toRealVec rel.xs)) = y := by
    rw [toRealMat_neg, toRealVec_neg, Matrix.neg_mulVec, ← sub_eq_add_neg x]
    abel
  rw [hy] at h₂
  rw [NonlinDASys.AlgRelation.algSet, Zonotope.materialise_eq]
  exact h₂

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
