module

public import CORALean.ContSet.SpectraShadow.Float.Operations.SupportCertified
public import CORALean.ContSet.SpectraShadow.Float.Operations.ContainsCertified

@[expose] public section

/-!
# Whether a polytopic shadow is a point, certified

CORA.cpp's `SpectraShadow::representsa` of a point or the origin while its programs are checked: a
point of the shadow at most `tol` from `p`, and the certified bounds along every axis at most `tol`
from that of `p`.

## Inputs
* `S` – spectrahedral shadow
* `H` – the rows of its inequality
* `guess` – variables of a point, of the solver
* `p` – the point
* `tol` – tolerance

## Output
* whether the shadow is proved to be `p` up to the tolerance; `false` proves nothing
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def SpectraShadow.pointCertified (S : SpectraShadow 𝕋 (Vec 𝕋 n)) (H : HalfspaceRows 𝕋)
    (guess : Array 𝕋) (p : Vec 𝕋 n) (tol : 𝕋) : Bool :=
  S.containsCertified H [guess] p tol &&
    (List.finRange n).all fun i => [one, neg one].all fun s =>
      match S.supportCertified H (Pi.single i s) with
      | .ok q => q.lower.any fun v =>
        (-ToRat.toRat v - ToRat.toRat s * ToRat.toRat (p i) ≤ ToRat.toRat tol : Bool)
      | .error _ => false

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
