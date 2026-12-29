module

public import CORALean.ContSet.Interval.Float.Interval
public import CORALean.Global.LinProg.Certify.Operations.ContainedCertified

@[expose] public section

/-!
# Whether a box is proved to hold a polytope

The rows `x_j ≤ sup_j` and `-x_j ≤ -inf_j` of the box follow from the rows `C x ≤ d`, each by an
exact certificate (`LinProg.containedCertified` without a tolerance). An empty polytope lies in
every box.

## Inputs
* `X` – box
* `C` – normals of the polytope
* `d` – offsets of the polytope

## Output
* whether the box is proved to hold the polytope; `false` proves nothing
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n k : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The rows `C x ≤ d` on the host. -/
@[step_of Interval.holdsRows]
def Interval.step_rowsOf (C : Mat 𝕋 k n) (d : Vec 𝕋 k) : HalfspaceRows 𝕋 :=
  ⟨n, Array.ofFn fun i => Array.ofFn (C i), Array.ofFn d, #[], #[]⟩


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Whether every bound of the box follows from the rows `C x ≤ d`. -/
def Interval.holdsRows (X : Interval (Vec 𝕋 n)) (C : Mat 𝕋 k n) (d : Vec 𝕋 k) : Bool :=
  let P := Interval.step_rowsOf C d
  let unit := diagonalBlock fun _ : Fin n => (one : 𝕋)
  LinProg.containedCertified zero (Interval.step_rowsOf unit X.sup) P &&
    LinProg.containedCertified zero (Interval.step_rowsOf (-unit) (-X.inf)) P

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
