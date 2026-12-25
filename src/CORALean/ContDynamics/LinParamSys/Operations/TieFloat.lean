module

public import CORALean.ContDynamics.LinParamSys.Operations.SeriesPowerFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.CorrCoeffLowTightFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.InvFactorialBoundsFloat
public import CORALean.ContSet.Interval.Float.Operations.MatPlus
public import CORALean.ContSet.Interval.Float.Operations.Smul

@[expose] public section

/-!
# `LinParamSys.tieFloat`, the correction mapping of a series

CORA's `priv_tie`: `F = Σ_{i=2..η} [κᵢ, 0] Pᵢ / i! ⊕ rem`, `κᵢ` a lower bound of
`i^{-i/(i-1)} - i^{-1/(i-1)}` and `Pᵢ` the box of the `i`-th power of the matrix times the step,
`η` the number of powers. Every step rounds outward.

## Inputs
* `zonoPowers` – matrix-zonotope powers
* `intPowers` – interval powers
* `rem` – remainder of the series

## Output
* interval matrix `F`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       25-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `priv_tie`: the boxes `[κᵢ, 0]` times the powers over `i!`, then the remainder. -/
def LinParamSys.tieFloat (zonoPowers : List (Zonotope (Mat 𝕋 n n)))
    (intPowers : List (Interval (Mat 𝕋 n n))) (rem : Interval (Mat 𝕋 n n)) :
    Interval (Mat 𝕋 n n) :=
  let term (i : ℕ) : Interval (Mat 𝕋 n n) :=                                -- [κᵢ, 0] Pᵢ / i!
    let w := MatExp.invFactorialBounds i
    (Interval.smul w.inf w.sup (Interval.smul (MatExp.corrCoeffLowTight i) zero
      (LinParamSys.seriesPower zonoPowers intPowers i))).materialiseMat
  let sum := (List.range (zonoPowers.length + intPowers.length - 2)).foldl
    (fun sum k => (Interval.matPlus sum (term (k + 3))).materialiseMat) (term 2)
  (Interval.matPlus sum rem).materialiseMat

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
