module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.ExpIntervalTaylorFloat
public import CORALean.ContDynamics.LinearSys.Operations.ExpSquaringFloat
public import CORALean.ContSet.Interval.Float.Operations.MagnitudeMat
public import CORALean.ContSet.Interval.Float.Operations.Point

@[expose] public section

/-!
# `LinearSys.expRemainderStoredFloat`, the remainder `E(Δt,η)` by scaling and squaring, stored

The matrix `LinearSys.expRemainderSquaringFloat` with both ends of an interval matrix equal to it,
all entries computed once: a matrix alone is a function, and its entries are computed anew at every
read, the squarings with them. `MatExp.exponentialRemainder` reads it here.

## Inputs
* `sys` – linear system
* `Δt` – step length
* `η` – Taylor order of the step
* `s` – halvings of `|A|Δt` before the enclosure (`halvingsFloat` of `|A|`)

## Output
* interval matrix `[W, W]`, `W` bounding the entrywise remainder from above
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `[W, W]`, `W ≥ E(Δt,η)` entrywise: `e^{|A|Δt}` by scaling and squaring, less the series up to
`η`. -/
def LinearSys.expRemainderStoredFloat (sys : LinearSys 𝕋 n) (Δt : 𝕋) (η s : ℕ) :
    Interval (Mat 𝕋 n n) :=
  let M := Interval.magnitudeMat (Interval.point sys.A)                  -- `|A|`
  let B := Interval.smul Δt Δt (Interval.point M)                        -- `[|A|Δt]`
  let T := MatExp.expIntervalTaylor B η                                  -- series up to order `η`
  let sysM : LinearSys 𝕋 n := { sys with A := M }                        -- the system of `|A|`
  let X := sysM.expSquaringFloat Δt Δt 16 s                              -- encloses `e^{|A|Δt}`
  let w : Mat 𝕋 n n := fun j k => subUp (X.sup j k) (T.inf j k)          -- the entries
  (⟨w, w⟩ : Interval (Mat 𝕋 n n)).materialiseMat

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
