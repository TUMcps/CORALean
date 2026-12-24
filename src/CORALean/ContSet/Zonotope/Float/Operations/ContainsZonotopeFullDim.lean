module

public import CORALean.ContSet.Interval.Float.Interval
public import CORALean.ContSet.Zonotope.Float.Operations.Basic
public import CORALean.Global.DetLaplace
public import CORALean.Global.Float.Interfaces
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `Zonotope.containsZonotopeFullDim`: `Z₁ ⊆ Z₂` by the facets of `Z₂`, decided exactly

CORA's `'exact:polymax'` at tolerance 0. The normals of the facets of a full-dimensional zonotope
are the cross products of every `n - 1` of its generators [1, Thm. 2]; `Z₁` is inside if along each
one the shift of the centers and the radius of `Z₁` are at most the radius of `Z₂`. The stored
numbers are decoded to ℚ (`ToRat`), so normals and comparisons are exact and a set that touches the
boundary passes. A zonotope without generators is a point.

## Inputs
* `Z₂` – outer zonotope
* `Z₁` – inner zonotope

## Output
* true when the outer set is full-dimensional and holds the inner

## References

* [1] [M. Althoff. "On Computing the Minkowski Difference of Zonotopes". arXiv preprint
      arXiv:1512.02794,
      2015.](../../../../../../references/2015/althoff-arxiv-minkowski-difference.md)
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {m : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The cross product of the generators of a list, in ℚ. -/
@[step_of Zonotope.containsZonotopeFullDim]
def Zonotope.step_normalRat (Z : Zonotope (Vec 𝕋 (m + 1))) (l : List (Fin Z.h))
    (h : l.length = m) : Fin (m + 1) → ℚ := fun i =>
  (-1) ^ (i : ℕ) * detLaplace m fun a b => ToRat.toRat (Z.G (l.get ⟨b, by omega⟩) (i.succAbove a))


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `|a · (c₁ - c₂)| + ∑ |a · G₁| ≤ ∑ |a · G₂|` for the normal `a` of every `n - 1` generators. -/
def Zonotope.containsZonotopeFullDim (Z₂ Z₁ : Zonotope (Vec 𝕋 (m + 1))) : Bool :=
  let q : 𝕋 → ℚ := ToRat.toRat
  -- 1. the generators of the outer set span the space: one lies off a plane of others
  ((List.sublistsLen m (List.finRange Z₂.h)).any fun l =>
      if h : l.length = m then
        let a := Vector.ofFn (Z₂.step_normalRat l h)
        (List.finRange Z₂.h).any fun k => ∑ i : Fin (m + 1), a[i] * q (Z₂.G k i) ≠ 0
      else false)
    -- 2. for the normal of every facet, the shift and the inner radius are at most the outer one
    && ((List.sublistsLen m (List.finRange Z₂.h)).all fun l =>
      if h : l.length = m then
        let a := Vector.ofFn (Z₂.step_normalRat l h)                      -- the normal, stored
        |∑ i : Fin (m + 1), a[i] * (q (Z₁.c i) - q (Z₂.c i))|
            + ∑ j, |∑ i : Fin (m + 1), a[i] * q (Z₁.G j i)|
          ≤ ∑ k, |∑ i : Fin (m + 1), a[i] * q (Z₂.G k i)|
      else true)
    -- 3. the error boxes nest
    && ((List.finRange (m + 1)).all fun i =>
      (q (Z₂.I_error.inf i) ≤ q (Z₁.I_error.inf i)
        ∧ q (Z₁.I_error.sup i) ≤ q (Z₂.I_error.sup i) : Bool))

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
