module

public import CORALean.ContSet.Zonotope.Float.Operations.MtimesMatZonotope
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-!
# The product of a matrix zonotope and a zonotope with CORA.cpp's order of generators

`Zonotope.mtimesMatZonotope` with the generators in the order `M c`, `C gⱼ`, `Gᵢ c`, `Gᵢ gⱼ`, the
last with `i` fastest. The order decides how later sums round and which generators a reduction
keeps.

## Inputs
* `M` – matrix zonotope
* `V` – zonotope

## Output
* zonotope around all products
-/

-- Authors:       Claude Sonnet 5.6, Claude Opus 5.6
-- Written:       25-December-2026
-- Last update:   29-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] {n m : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `M V` with the generators in CORA.cpp's order: `M c`, `C gⱼ`, `Gᵢ c`, `Gᵢ gⱼ`, `i` fastest. -/
def LinParamSys.matZonoTimesFloat (M : Zonotope (Mat 𝕋 n m)) (V : Zonotope (Vec 𝕋 m)) :
    Zonotope (Vec 𝕋 n) :=
  let P := Zonotope.mtimesMatZonotope M V                            -- `Gᵢ gⱼ` with `j` fastest
  let σ : Fin (M.h * V.h) ≃ Fin (M.h * V.h) := (finCongr (Nat.mul_comm _ _)).trans
    (finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans finProdFinEquiv))
  let e : Fin (V.h + M.h + M.h * V.h) ≃ Fin (V.h + M.h + M.h * V.h) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl _) σ).trans finSumFinEquiv)
  { h := V.h + M.h + M.h * V.h, c := P.c, G := fun k => P.G (e k), I_error := P.I_error }

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
