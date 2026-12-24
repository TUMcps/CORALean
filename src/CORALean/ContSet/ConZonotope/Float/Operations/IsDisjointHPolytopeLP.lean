module

public import CORALean.ContSet.ConZonotope.Float.Operations.ExcessHPolytope

@[expose] public section

/-!
# Whether a constrained zonotope and a polytope share no point, by one linear program

CORA.cpp's exact test of `Polytope::is_intersecting`: the sets are apart if the program of
`excessHPolytope` is proved empty, or the least excess proved at least the threshold (CORA.cpp's
`kPolytopeMeet`, `1e-6`). Any positive threshold proves it; a set that only touches the polytope, or
stays outside by less, counts as meeting it.

## Inputs
* `boxRows` – whether the bounds of the factors enter as rows
* `cZ` – constrained zonotope
* `P` – H-polytope
* `ε` – threshold

## Output
* `true` only if the sets share no point
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- Whether the certificate proves the sets apart. -/
@[step_of ConZonotope.isDisjointHPolytopeLP]
def ConZonotope.step_provesApart (ε : 𝕋) (q : LinProgCertificate 𝕋) : Bool :=
  q.empty || (ltStrict zero ε && q.lower.any fun v => le ε v)


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `true` only if the certificate of the least excess proves that the sets share no point. -/
def ConZonotope.isDisjointHPolytopeLP (boxRows : Bool) (cZ : ConZonotope 𝕋 (Vec 𝕋 n))
    (P : HPolytope 𝕋 (Vec 𝕋 n)) (ε : 𝕋) : Bool :=
  match cZ.excessHPolytope boxRows P with
  | .ok q => ConZonotope.step_provesApart ε q
  | .error _ => false

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
