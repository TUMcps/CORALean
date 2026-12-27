module

public import CORALean.ContSet.Taylm.Float.Operations.ConstSparse
public import CORALean.ContSet.Taylm.Float.Operations.PlusMerged
public import CORALean.ContSet.Taylm.Float.Operations.PowBinary
public import CORALean.ContSet.Taylm.Float.Operations.Scale
public import CORALean.ContSet.Taylm.Float.Operations.TimesMerged
public import CORALean.ContSet.PolyZonotope.Float.PolyZonotope

@[expose] public section

/-!
# The Taylor models of a polynomial zonotope, in CORA.cpp's order

CORA.cpp's `Taylm::from_poly_zonotope`: the factors, then the independent generators, are the
variables `aⱼ` (models `1 · aⱼ` of order `N`). The monomial of generator `l` is `1` times
`aₖ ^ Eₖₗ` for each `Eₖₗ > 0` (`timesMerged`, `powBinary`); coordinate `i` is `cᵢ` plus `Gₗᵢ`
times each monomial plus `GIⱼᵢ aₚ₊ⱼ`, left to right (`scale`, `plusMerged`). The error box joins
that of each model. The models hold the set (`PolyZonotope.taylmCora_contains`), and at
round-to-nearest they are CORA.cpp's bit for bit; `PolyZonotope.taylm` is the exact float
conversion, with one term per generator.

## Inputs
* `N` – the order of the models
* `pZ` – polynomial zonotope

## Output
* the model of every coordinate, over `p + q` variables
-/

-- Authors:       Claude Opus 5.5, Claude Opus 5.6
-- Written:       15-December-2026
-- Last update:   27-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- CORA.cpp's Taylor models of the coordinates of a polynomial zonotope. -/
def PolyZonotope.taylmCora (N : ℕ) (pZ : PolyZonotope (Vec 𝕋 n)) :
    Fin n → Taylm 𝕋 (pZ.p + pZ.q) :=
  -- 1. the variables: the unit range `1 · aⱼ`, the factors, then the independent generators
  let a : Fin (pZ.p + pZ.q) → Taylm 𝕋 (pZ.p + pZ.q) := fun j =>
    ⟨[(one, Pi.single j 1)], ⟨zero, zero⟩, ⟨zero, zero⟩, N⟩
  -- 2. the monomial of every dependent generator, computed once
  let mono : Array (Taylm 𝕋 (pZ.p + pZ.q)) := Array.ofFn fun l : Fin pZ.h =>
    (List.finRange pZ.p).foldl (fun t k =>
      if 0 < pZ.E k l then Taylm.timesMerged N t ((a (Fin.castAdd pZ.q k)).powBinary (pZ.E k l))
      else t) (Taylm.constSparse (pZ.p + pZ.q) one N)
  -- 3. coordinate `i`: the center, the dependent generators, the independent ones
  fun i =>
    let t := Taylm.constSparse (pZ.p + pZ.q) (pZ.c i) N
    let t := (List.finRange pZ.h).foldl (fun t l =>
      t.plusMerged ((mono.getD l.val t).scale (pZ.G l i))) t
    let t := (List.finRange pZ.q).foldl (fun t j =>
      t.plusMerged ((a (Fin.natAdd pZ.p j)).scale (pZ.GI j i))) t
    -- 4. the error box of the set, joined to that of the model
    { t with I_error := ⟨addDown t.I_error.inf (pZ.I_error.inf i),
        addUp t.I_error.sup (pZ.I_error.sup i)⟩ }

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
