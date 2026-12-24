module

public import CORALean.ContSet.PolyZonotope.Float.Operations.LinComb
public import CORALean.ContSet.VPolytope.Float.VPolytope

@[expose] public section

/-!
# CORA's `polyZonotope(P)` of a polytope: the hull of the vertices, pair by pair

CORA's `aux_polyZonotope_nD`: every vertex is a point set, and the sets are joined two by two by
their convex hull `enclose` (here `linComb`, on factors of their own) until one is left. CORA
pairs nearest neighbours; here the order is the given one, which changes the representation and
not the set. CORA's planar branch, which shares factors, is not modelled. A vertex polytope's
error box is added to the result's.

## Inputs
* `P` – polytope in vertex form

## Output
* polynomial zonotope enclosing the hull of the vertices
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


/-- The polynomial zonotope of one point. -/
def PolyZonotope.pointSet (v : Vec 𝕋 n) : PolyZonotope (Vec 𝕋 n) :=
  ⟨0, 0, 0, v, Fin.elim0, fun k => k.elim0, Fin.elim0, Interval.origin n⟩

/-- One level: the first set with the second, the third with the fourth; an odd last one stays. -/
def PolyZonotope.hullLevel : List (PolyZonotope (Vec 𝕋 n)) → List (PolyZonotope (Vec 𝕋 n))
  | a :: b :: l => a.linComb b :: PolyZonotope.hullLevel l
  | l => l

/-- At most `k` levels; a list of at most `2 ^ k` sets is then one set. -/
def PolyZonotope.hullLevels :
    ℕ → List (PolyZonotope (Vec 𝕋 n)) → List (PolyZonotope (Vec 𝕋 n))
  | 0, l => l
  | k + 1, l => PolyZonotope.hullLevels k (PolyZonotope.hullLevel l)


-- =====================================  MAIN DEFINITION  ====================================== --

/-- CORA's `polyZonotope(P)` from the vertices; the origin for a polytope without vertices. -/
def VPolytope.polyZonotopeHull (P : VPolytope (Vec 𝕋 n)) : PolyZonotope (Vec 𝕋 n) :=
  -- the vertices as point sets, joined level by level
  let l := PolyZonotope.hullLevels P.k (List.ofFn fun i => PolyZonotope.pointSet (P.V i))
  let pZ := l.headD (PolyZonotope.pointSet fun _ => zero)
  -- the polytope's own error box
  { pZ with I_error := pZ.I_error.plus P.I_error }

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
