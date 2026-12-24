module

public import CORALean.ContSet.Interval.Float.Operations.Basic
public import CORALean.ContSet.Zonotope.Float.Operations.ContainsZonotopeFullDim

@[expose] public section

/-!
# `Zonotope.containsZonotopeFacets`: `Z₁ ⊆ Z₂` for a `Z₂` of any rank, decided exactly

CORA's `'exact:polymax'` at tolerance 0, for flat outer sets too. An elimination over ℚ gives a
basis of the span of the outer generators, whose vectors are one at their own pivot coordinate and
zero at the others. A point of the span is then given by its `r` pivot coordinates, so `Z₁` is
inside if its center shift and its generators meet the equations of the span and the facet test
[1, Thm. 2] holds at the pivots, where `Z₂` has full dimension (`containsZonotopeFullDim`). At full
rank the pivots are all coordinates and no equation is left; without generators `Z₂` is a point.

## Inputs
* `Z₂` – outer zonotope
* `Z₁` – inner zonotope

## Output
* true when the outer set holds the inner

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

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- One vector more: reduced by the basis; if something is left, it is divided by its first nonzero
entry, the pivot, and the others are cleared there. -/
@[step_of Zonotope.containsZonotopeFacets]
def Zonotope.step_eliminate (B : List (Fin n × Vector ℚ n)) (g : Vector ℚ n) :
    List (Fin n × Vector ℚ n) :=
  if B.length = n then B else
    let v := B.foldl (fun v b => Vector.ofFn fun i => v[i] - g[b.1] * b.2[i]) g
    match (List.finRange n).find? fun i => v[i] ≠ 0 with
    | none => B
    | some p =>
      let w := Vector.ofFn fun i : Fin n => v[i] / v[p]
      (B.map fun b => (b.1, Vector.ofFn fun i : Fin n => b.2[i] - b.2[p] * w[i])) ++ [(p, w)]

/-- A basis of the span of the generators, one at its pivot and zero at the pivots of the others. -/
@[step_of Zonotope.containsZonotopeFacets]
def Zonotope.step_spanBasis (Z : Zonotope (Vec 𝕋 n)) : List (Fin n × Vector ℚ n) :=
  (List.finRange Z.h).foldl
    (fun B k => Zonotope.step_eliminate B (Vector.ofFn fun i => ToRat.toRat (Z.G k i))) []

/-- Whether `x` is the combination of the basis with its own entries at the pivots. -/
@[step_of Zonotope.containsZonotopeFacets]
def Zonotope.step_inSpan (B : List (Fin n × Vector ℚ n)) (x : Fin n → ℚ) : Bool :=
  (List.finRange n).all fun i => (x i = ∑ j : Fin B.length, x (B.get j).1 * (B.get j).2[i] : Bool)

/-- The coordinates at the pivots, without the error box. -/
@[step_of Zonotope.containsZonotopeFacets]
def Zonotope.step_atPivots (Z : Zonotope (Vec 𝕋 n)) {r : ℕ} (p : Fin r → Fin n) :
    Zonotope (Vec 𝕋 r) :=
  { h := Z.h, c := fun j => Z.c (p j), G := fun k j => Z.G k (p j), I_error := Interval.origin r }

/-- The facet test at the pivots; without a pivot both sets are the same point. -/
@[step_of Zonotope.containsZonotopeFacets]
def Zonotope.step_facetsAtPivots (B : List (Fin n × Vector ℚ n)) (Z₂ Z₁ : Zonotope (Vec 𝕋 n)) :
    Bool :=
  match h : B.length with
  | 0 => true
  | m + 1 =>
    let p : Fin (m + 1) → Fin n := fun j => (B.get (j.cast h.symm)).1
    (Z₂.step_atPivots p).containsZonotopeFullDim (Z₁.step_atPivots p)


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The equations of the span, the facets at the pivots, and the error boxes. -/
def Zonotope.containsZonotopeFacets (Z₂ Z₁ : Zonotope (Vec 𝕋 n)) : Bool :=
  let q : 𝕋 → ℚ := ToRat.toRat
  let B := Z₂.step_spanBasis
  -- 1. the equations of the span hold for every generator and for the shift of the centers
  ((List.finRange Z₂.h).all fun k => Zonotope.step_inSpan B fun i => q (Z₂.G k i))
    && Zonotope.step_inSpan B (fun i => q (Z₁.c i) - q (Z₂.c i))
    && ((List.finRange Z₁.h).all fun k => Zonotope.step_inSpan B fun i => q (Z₁.G k i))
    -- 2. the facet test at the pivots
    && Zonotope.step_facetsAtPivots B Z₂ Z₁
    -- 3. the error boxes nest
    && ((List.finRange n).all fun i =>
      (q (Z₂.I_error.inf i) ≤ q (Z₁.I_error.inf i)
        ∧ q (Z₁.I_error.sup i) ≤ q (Z₂.I_error.sup i) : Bool))

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
