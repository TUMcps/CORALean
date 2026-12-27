module

public import CORALean.ContSet.Conversion.Real.Operations.Ellipsoid_to_ConPolyZono
public import CORALean.ContSet.ConPolyZono.Float.ConPolyZono
public import CORALean.ContSet.Conversion.Float.Operations.Basic
public import CORALean.ContSet.Conversion.Float.Operations.Interval_to_Zonotope
public import CORALean.ContSet.Ellipsoid.Float.Ellipsoid
public import CORALean.ContSet.Ellipsoid.Float.Operations.BoxRadius
public import CORALean.ContSet.Ellipsoid.Float.Operations.IsOuterFactor
public import CORALean.ContSet.Ellipsoid.Float.Operations.OuterFactor
public import CORALean.ContSet.Interval.Float.Operations.Basic
public import CORALean.ContSet.Interval.Float.Operations.Materialise
public import CORALean.ContSet.Interval.Float.Operations.Point
public import CORALean.ContSet.InflatedContSet.Theorems.MonoSubset

@[expose] public section

/-!
# An ellipsoid as a constrained polynomial zonotope, over a floating-point scalar

CORA's construction with its factor `G = V √D` of `Q` replaced by `outerFactor`, a factor from
above that `isOuterFactor` certifies (`G Gᵀ ⪰ Q`): the constraint entries `one`, `neg (half one)`
and the point `half one` are stored exactly, and the center is copied. Where the factor is not
certified, the result is that of the ellipsoid's box `q ± sqrt(diag(Q))`. CORA.cpp's numbers at
`nearest`.

## Inputs
* `E` – ellipsoid

## Output
* constrained polynomial zonotope enclosing the ellipsoid
-/

-- Authors:       Claude Opus 5.5
-- Written:       03-October-2026
-- Last update:   19-October-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic InflatedContSet

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


/-- The conversion with a given factor `G`: `c = q`, the columns of `G`, and `Σ αᵢ² - β/2 = 1/2`.
Every entry is copied or exact. -/
def Ellipsoid.conPolyZonoOfFactor (G : Mat 𝕋 n n) (q : Vec 𝕋 n) (I : Interval (Vec 𝕋 n)) :
    ConPolyZono 𝕋 (Vec 𝕋 n) where
  p := n + 1
  h := n
  qI := 0
  c := q
  -- the factor's columns are the dependent generators
  G := fun l i => G i l
  E := Real.ConPolyZono.padE (Real.PolyZonotope.identE n) 1
  GI := Fin.elim0
  cons := ⟨1, n + 1, fun _ j => if j.val < n then one else neg (half one),
    fun r c => if r = c then (if c.val < n then 2 else 1) else 0, fun _ => half one,
    fun _ => zero, fun _ => .eq, Interval.unit (n + 1)⟩
  cons_eq := fun _ => rfl
  cons_dom := rfl
  I_error := I


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The conversion with the certified factor, or with the box where there is none. -/
def Ellipsoid.conPolyZono (E : Ellipsoid 𝕋 n) : ConPolyZono 𝕋 (Vec 𝕋 n) :=
  -- a factor of `Q` from above, stored
  let G := (Interval.point (Ellipsoid.outerFactor E.Q)).materialiseMat.inf
  if Ellipsoid.isOuterFactor E.Q G then Ellipsoid.conPolyZonoOfFactor G E.q E.I_error
  -- not certified: the box
  else
    let r := Ellipsoid.boxRadius 64 E
    ((⟨fun i => subDown (E.q i) (r i), fun i => addUp (E.q i) (r i)⟩ :
      Interval (Vec 𝕋 n)).plus E.I_error).zonotope.conPolyZono

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
