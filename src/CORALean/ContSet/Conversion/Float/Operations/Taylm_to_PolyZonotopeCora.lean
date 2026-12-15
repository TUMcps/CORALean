module

public import CORALean.ContSet.PolyZonotope.Float.Operations.Construct
public import CORALean.ContSet.Taylm.Float.Taylm

@[expose] public section

/-!
# An array of Taylor models as a polynomial zonotope, in CORA.cpp's order

CORA.cpp's `Taylm::poly_zonotope`: model `i` is coordinate `i`, the variables the factors. Each
term of degree at least `1` is a generator along coordinate `i`, model after model in stored
order; the constant term goes into the center. The remainder `[l, u]` adds `(l + u) / 2` to the
center and the independent generator `(u - l) / 2 · eᵢ`; then CORA's constructor. The center is
rounded up, its gap in the error box. `Taylm.polyZonotope` is the sound definition; this one
agrees with CORA.cpp bit for bit at round-to-nearest, and no theorem about its set is stated.

## Inputs
* `T` – Taylor models, one per coordinate, over common variables
* `order` – column order of CORA's constructor

## Output
* polynomial zonotope over the variables, one independent generator per coordinate
-/

-- Authors:       Claude Opus 5.5
-- Written:       15-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {k m : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- CORA.cpp's polynomial zonotope of a list of Taylor models. -/
def Taylm.polyZonotopeCora (T : Fin m → Taylm 𝕋 k) (order : ℕ → Array (Array ℕ) → Array ℕ) :
    PolyZonotope (Vec 𝕋 m) :=
  -- 1. a term is constant when it has no variable
  let isConst : (𝕋 × (Fin k → ℕ)) → Bool := fun a => (List.finRange k).all fun j => a.2 j == 0
  -- 2. the terms of degree at least 1, model by model, with their coordinate
  let gens : List (Fin m × 𝕋 × (Fin k → ℕ)) := (List.finRange m).flatMap fun i =>
    ((T i).terms.filter fun a => !isConst a).map fun a => (i, a.1, a.2)
  -- 3. the constant terms added to zero, rounded down and up
  let cst : Fin m → 𝕋 × 𝕋 := fun i => ((T i).terms.filter isConst).foldl
    (fun acc a => (addDown acc.1 a.1, addUp acc.2 a.1)) (zero, zero)
  -- 4. the remainders' midpoints added, down and up (`/ 2`: `half` of a subnormal is NaN)
  let two := addUp one one
  let cD : Vec 𝕋 m := fun i =>
    addDown (cst i).1 (divDown (addDown (T i).rem.inf (T i).rem.sup) two)
  let cU : Vec 𝕋 m := fun i => addUp (cst i).2 (divUp (addUp (T i).rem.inf (T i).rem.sup) two)
  -- 5. the radii of the remainders, one independent generator per coordinate
  let GI : Fin m → Vec 𝕋 m := fun j i =>
    if j = i then divUp (subUp (T i).rem.sup (T i).rem.inf) two else zero
  -- 6. the set, then CORA's constructor
  let P : PolyZonotope (Vec 𝕋 m) :=
    { p := k, h := gens.length, q := m, c := cU,
      G := fun l i => if (gens.get l).1 = i then (gens.get l).2.1 else zero,
      E := fun j l => (gens.get l).2.2 j, GI := GI,
      I_error := ⟨fun i => addDown (subDown (cD i) (cU i)) (T i).I_error.inf,
        fun i => (T i).I_error.sup⟩ }
  P.construct order

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
