module

public import CORALean.ContSet.SpectraShadow.Float.Operations.LmiHolds
public import CORALean.Global.LinProg.Certify.Operations.RepairRows

@[expose] public section

/-!
# A point of a shadow, proved by exact variables

CORA.cpp's `SpectraShadow::contains` of a point while its programs are checked: `true` if one of the
solver's proposals for the variables, as it is or moved onto the rows of the inequality, solves the
inequality over the rationals and gives a point at most `reach` from `p` in every coordinate.

## Inputs
* `S` – spectrahedral shadow
* `H` – the linear rows of its inequality, a hint
* `hints` – the solver's variables
* `p` – point
* `reach` – how far the point may lie from the set, per coordinate

## Output
* whether the point is proved within `reach` of the set; `false` proves nothing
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

def SpectraShadow.containsCertified (S : SpectraShadow 𝕋 (Vec 𝕋 n)) (H : HalfspaceRows 𝕋)
    (hints : List (Array 𝕋)) (p : Vec 𝕋 n) (reach : 𝕋) : Bool :=
  hints.any fun b =>
    let x := b.map ToRat.toRat
    -- the candidates, in the order in which they are tried
    [x, repairRows H 0 x, repairRows H (1 / 2 ^ 30) x].any fun y =>
      let β : Fin S.m → ℚ := fun l => y.getD l 0
      S.lmiHolds β && (List.finRange n).all fun i =>
        (|ToRat.toRat (S.c i) + ∑ l, ToRat.toRat (S.G l i) * β l - ToRat.toRat (p i)| ≤
          ToRat.toRat reach : Bool)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
