module

public import CORALean.ContSet.Interval.Float.Operations.HalveCora
public import CORALean.ContSet.PolyZonotope.Float.Operations.Construct
public import CORALean.ContSet.Taylm.Float.Taylm

@[expose] public section

/-!
# An array of Taylor models as a polynomial zonotope, in CORA.cpp's order

CORA.cpp's `Taylm::poly_zonotope`: model `i` is coordinate `i`, the variables the factors. Each
term of degree at least `1` is a generator along coordinate `i`, model after model in stored
order; the constant term goes into the center. The remainder `[l, u]` adds `(l + u) / 2` to the
center and the independent generator `(u - l) / 2 · eᵢ`; then CORA's constructor. The center is
rounded up, its gap in the error box beside those of the models. The set holds the models
(`Taylm.polyZonotopeCora_contains`), and at round-to-nearest it is CORA.cpp's bit for bit;
`Taylm.polyZonotope` keeps the constant terms and the remainder apart.

## Inputs
* `T` – Taylor models, one per coordinate, over common variables
* `order` – column order of CORA's constructor

## Output
* polynomial zonotope over the variables, one independent generator per coordinate
-/

-- Authors:       Claude Opus 5.5, Claude Opus 5.6
-- Written:       15-December-2026
-- Last update:   27-December-2026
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
  -- 4. the remainders' midpoints added, down and up
  let mid := Interval.halveCora (𝕋 := 𝕋) (n := m)
    ⟨fun i => addDown (T i).rem.inf (T i).rem.sup, fun i => addUp (T i).rem.inf (T i).rem.sup⟩
  let cD : Vec 𝕋 m := fun i => addDown (cst i).1 (mid.inf i)
  let cU : Vec 𝕋 m := fun i => addUp (cst i).2 (mid.sup i)
  -- 5. the radii of the remainders, one independent generator per coordinate
  let rad := Interval.halveCora (𝕋 := 𝕋) (n := m)
    ⟨fun i => subDown (T i).rem.sup (T i).rem.inf, fun i => subUp (T i).rem.sup (T i).rem.inf⟩
  let GI : Fin m → Vec 𝕋 m := fun j i => if j = i then rad.sup i else zero
  -- 6. the set, then CORA's constructor
  let P : PolyZonotope (Vec 𝕋 m) :=
    { p := k, h := gens.length, q := m, c := cU,
      G := fun l i => if (gens.get l).1 = i then (gens.get l).2.1 else zero,
      E := fun j l => (gens.get l).2.2 j, GI := GI,
      I_error := ⟨fun i => addDown (subDown (cD i) (cU i))
          (minimum (T i).I_error.inf (T i).I_error.sup),
        fun i => maximum (T i).I_error.inf (T i).I_error.sup⟩ }
  P.construct order

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
