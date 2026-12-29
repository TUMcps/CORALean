module

public import CORALean.ContSet.SpectraShadow.Float.Operations.SupportCertified

@[expose] public section

/-!
# Whether a shadow is bounded, certified

CORA.cpp's `SpectraShadow::is_bounded` while its programs are checked: a certified bound along every
axis, both ways.

## Inputs
* `S` – spectrahedral shadow
* `H` – the rows of its inequality
* `Y` – the dual matrices, for the axis `i` upward at `2i`, downward at `2i + 1`

## Output
* whether the shadow is proved bounded; `false` proves nothing
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   29-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def SpectraShadow.boundedCertified (S : SpectraShadow 𝕋 (Vec 𝕋 n)) (H : HalfspaceRows 𝕋)
    (Y : ℕ → Option (Array (Array ℚ))) : Bool :=
  (List.finRange n).all fun i => [(one, 0), (neg one, 1)].all fun s =>
    match S.supportCertified H (Y (2 * i + s.2)) (Pi.single i s.1) with
    | .ok q => q.lower.isSome || q.empty
    | .error _ => false

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
