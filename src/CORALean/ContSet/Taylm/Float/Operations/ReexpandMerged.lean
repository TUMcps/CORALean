module

public import CORALean.ContSet.Taylm.Float.Operations.AccumTerms
public import CORALean.ContSet.Taylm.Float.Operations.Reexpand

@[expose] public section

/-!
# `Taylm.reexpandMerged`

CORA's `reexpand` in CORA.cpp's order: the terms of `Taylm.reexpand` one after another added to an
ordered list, equal monomials merged, and the coefficients that are exactly `0` dropped. What the
merging costs goes to the error box.

## Inputs
* `m` – center of the sub-box
* `r` – radius of the sub-box
* `T` – Taylor model

## Output
* Taylor model re-expanded onto the sub-box, each monomial once
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def Taylm.reexpandMerged (m r : Vec 𝕋 n) (T : Taylm 𝕋 n) : Taylm 𝕋 n :=
  let E := T.reexpand m r
  let K := Taylm.accumTerms [] E.terms
  -- a coefficient that compares equal to zero both ways contributes nothing
  { terms := K.1.filter fun a => !(le a.1 zero && le zero a.1)
    rem := E.rem
    I_error := ⟨subDown E.I_error.inf K.2, addUp E.I_error.sup K.2⟩
    maxOrder := E.maxOrder }

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
