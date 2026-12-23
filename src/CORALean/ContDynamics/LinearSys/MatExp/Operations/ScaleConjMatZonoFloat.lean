module

public import CORALean.ContSet.Zonotope.Float.Operations.MaterialiseMat
public import CORALean.ContSet.Zonotope.Float.Operations.OfEntryBoundsMat

@[expose] public section

/-!
# A float matrix zonotope in balanced states

`S⁻¹ M S` for `S = diag s`: the entry `(i, j)` of the center, of every generator and of the error
box times `sⱼ / sᵢ`, rounded both ways. With powers of two for `s` (`MatExp.balanceScalesFloat`)
nothing rounds, and the number of generators stays.

## Inputs
* `s` – positive scales
* `M` – matrix zonotope

## Output
* matrix zonotope enclosing `S⁻¹ A S` for every member `A`
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `S⁻¹ M S` for `S = diag s`, `s` positive. -/
def MatExp.scaleConjMatZono (s : Vec 𝕋 n) (M : Zonotope (Mat 𝕋 n n)) : Zonotope (Mat 𝕋 n n) :=
  let dn : Mat 𝕋 n n → Mat 𝕋 n n := fun X i j => divDown (mulDown (X i j) (s j)) (s i)
  let up : Mat 𝕋 n n → Mat 𝕋 n n := fun X i j => divUp (mulUp (X i j) (s j)) (s i)
  (Zonotope.ofEntryBoundsMat (dn M.c) (up M.c) (fun k => dn (M.G k)) (fun k => up (M.G k))
    ⟨dn M.I_error.inf, up M.I_error.sup⟩).materialiseMat

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
