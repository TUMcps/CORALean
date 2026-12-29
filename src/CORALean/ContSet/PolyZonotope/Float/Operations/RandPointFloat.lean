module

public import CORALean.Global.Float.FloatOps

@[expose] public section

/-!
# A random point of a polynomial zonotope from its factors

`c + G m + GI b`, with the monomials `m_j = ∏ a_k^E[k,j]` as repeated products: the point of
CORA.cpp's `PolyZonotope::rand_point` at the factors that it drew.

## Inputs
* `c` – center
* `G` – dependent generators, one per column
* `E` – exponents, one column per dependent generator
* `GI` – independent generators, one per column
* `a` – dependent factors
* `b` – independent factors

## Output
* the drawn point of the set
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n p h q : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Each monomial multiplied factor by factor from one, then the two dot products added. -/
def PolyZonotope.randPointFloat (c : Vec 𝕋 n) (G : Mat 𝕋 n h) (E : Fin p → Fin h → ℕ)
    (GI : Mat 𝕋 n q) (a : Vec 𝕋 p) (b : Vec 𝕋 q) : Vec 𝕋 n :=
  -- the monomial of each dependent generator
  let mono : Vec 𝕋 h := fun j => (List.finRange p).foldl
    (fun acc k => mulUp acc ((List.range (E k j)).foldl (fun x _ => mulUp x (a k)) one)) one
  -- center, dependent part, independent part
  fun i => addUp (addUp (c i) (dotUp (G i) mono)) (dotUp (GI i) b)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
