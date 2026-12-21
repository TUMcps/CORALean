module

public import CORALean.ContDynamics.NonlinearSys.Operations.DynExprEncloseFloat
public import CORALean.Global.Float.SoundFloatArithmetic

@[expose] public section

/-!
# Where a tree is evaluated on boxes within the domain of its functions

The domain conditions of `div`, `log`, `tan` and negative powers on the boxes
`DynExpr.encloseFloat` computes over `X`, `U`: a certified nonzero divisor, a certified positive
argument of `log`, a `tan` certified free of poles. `sqrt` and `atan` are total and need none; `exp`
needs the scalar's own, as in `DynExpr.IsSmooth`.

## Inputs
* `p` – tuning of the interval functions
* `X` – state box
* `U` – input box

## Output
* the proposition that every operation of the tree is within its domain on these boxes
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Every operation of the tree is within its domain on the boxes computed over `X`, `U`. -/
def DynExpr.IsInDomain (p : ℕ) (X : Float.Interval (Vec 𝕋 n)) (U : Float.Interval (Vec 𝕋 m)) :
    DynExpr 𝕋 → Prop
  | .zero | .one | .const _ | .x _ | .u _ => True
  | .add a b | .sub a b | .mul a b => IsInDomain p X U a ∧ IsInDomain p X U b
  | .neg a | .sin a | .cos a | .sqrt a | .atan a => IsInDomain p X U a
  | .exp a => (elemOverride (𝕋 := 𝕋)).isSome ∧ IsInDomain p X U a
  | .div a b => IsInDomain p X U a ∧ IsInDomain p X U b ∧
      ∀ i, ltStrict FloatOps.zero ((b.encloseFloat p X U).inf i) = true
        ∨ ltStrict ((b.encloseFloat p X U).sup i) FloatOps.zero = true
  | .log a => IsInDomain p X U a ∧ 0 < toReal ((a.encloseFloat p X U).inf 0)
  | .tan a => IsInDomain p X U a ∧ ((Float.Interval.tan p (a.encloseFloat p X U)).lo 0).isSome
      ∧ ((Float.Interval.tan p (a.encloseFloat p X U)).hi 0).isSome
  | .pow a k => IsInDomain p X U a ∧ (0 ≤ k ∨
      let P := Float.Interval.power (a.encloseFloat p X U) (-k).toNat
      ∀ i, ltStrict FloatOps.zero (P.inf i) = true ∨ ltStrict (P.sup i) FloatOps.zero = true)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
