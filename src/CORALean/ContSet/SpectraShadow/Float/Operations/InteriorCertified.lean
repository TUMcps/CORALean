module

public import CORALean.Global.StepOf
public import CORALean.ContSet.SpectraShadow.Float.Operations.LmiHolds
public import CORALean.Global.LinProg.Certify.Operations.RepairRows

@[expose] public section

/-!
# An interior point of a shadow, proved by exact variables

CORA.cpp's `SpectraShadow::is_full_dim` while its programs are checked. Variables `y` that solve the
matrix inequality, and for every coordinate a direction `δ` of them that keeps the equalities and
moves the point along `eᵢ`: the shadow holds the points `x ± tol eᵢ` about the point `x` of `y`, and
what lies between them.

## Inputs
* `S` – spectrahedral shadow
* `H` – the linear rows of its inequality, a hint
* `guess` – variables about the middle of the set, of the solver
* `tol` – the thickness that is refused, positive

## Output
* whether an interior point is proved; `false` proves nothing
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- Variables `δ` that keep the equalities of `H` and move the point along `eᵢ`. -/
@[step_of SpectraShadow.interiorCertified]
def SpectraShadow.step_axis (S : SpectraShadow 𝕋 (Vec 𝕋 n)) (H : HalfspaceRows 𝕋) (i : Fin n) :
    Array ℚ :=
  let keep := (List.range H.be.size).toArray.map fun r =>
    Array.ofFn fun l : Fin S.m => ToRat.toRat ((H.Ae.getD r #[]).getD l zero)
  let move := Array.ofFn fun k => Array.ofFn fun l => ToRat.toRat (S.G l k)
  let t := (List.range H.be.size).toArray.map (fun _ => (0 : ℚ)) ++
    Array.ofFn fun k => if k = i then 1 else 0
  (LinProg.solveQ (keep ++ move) t S.m).getD #[]


-- =====================================  MAIN DEFINITION  ====================================== --

def SpectraShadow.interiorCertified (S : SpectraShadow 𝕋 (Vec 𝕋 n)) (H : HalfspaceRows 𝕋)
    (guess : Array 𝕋) (tol : 𝕋) : Bool :=
  let y := repairRows H 0 (guess.map ToRat.toRat)
  let β : Fin S.m → ℚ := fun l => y.getD l 0
  let ε := ToRat.toRat tol
  (0 < ε : Bool) && S.lmiHolds β && (List.finRange n).all fun i =>
    let d := S.step_axis H i
    let δ : Fin S.m → ℚ := fun l => d.getD l 0
    -- the direction, and a step both ways
    ((List.finRange n).all fun k =>
      (∑ l, ToRat.toRat (S.G l k) * δ l = if k = i then 1 else 0 : Bool)) &&
      S.lmiHolds (fun l => β l + ε * δ l) && S.lmiHolds fun l => β l - ε * δ l

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
