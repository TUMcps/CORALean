module

public import CORALean.ContDynamics.LinearSys.Definitions.LinErrorBound
public import CORALean.Global.Float.FloatOps

@[expose] public section

/-!
# The constructor of CORA's `linErrorBound`

CORA.cpp's `LinErrorBound(emax, tFinal)`: the bookkeeping of CORA's tuning of [1, Alg. 2] before
the first step, every list empty, every coefficient and bracket zero (the lower ends met). It is
refused unless `emax` is finite and positive and `tFinal` finite and not negative.

## Inputs
* `emax` – error margin
* `tFinal` – time horizon

## Output
* the object, `none` if refused

## References

* [1] [M. Wetzlinger, N. Kochdumper, S. Bak and M. Althoff. "Fully-Automated Verification of Linear
      Systems Using Inner- and Outer-Approximations of Reachable Sets". IEEE Transactions on
      Automatic Control,
      2023.](../../../../../references/2023/wetzlinger-fully-automated-verification.md)
-/

-- Authors:       Claude Opus 5.5
-- Written:       16-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `linErrorBound(emax, tFinal)`; `none` where CORA raises an error. -/
def LinearSys.linErrorBoundInitFloat (emax tFinal : 𝕋) : Option (LinearSys.LinErrorBound 𝕋) :=
  -- the margin is a positive number, the horizon not negative
  let inf : 𝕋 := divUp one zero
  let finite := fun x : 𝕋 => !ToRat.isNaN x && ltStrict (neg inf) x && ltStrict x inf
  if !(finite emax && ltStrict zero emax) || !(finite tFinal && le zero tFinal) then none else
  -- the lists empty, the coefficients and brackets zero
  let br : LinearSys.LinErrorBound.Bracket 𝕋 := ⟨zero, zero, zero, true⟩
  some {
    emax, tFinal, timeSteps := [], stepAcc := [], stepRed := [], seqNonacc := []
    cumAcc := [], cumRed := [], boundAcc := [], boundRed := [], boundRedMax := zero
    boundRem := [], boundRemacc := [], boundAccOk := [], boundNonaccOk := [], idvPUtkplus1 := []
    idvF := [], idvG := [], idvLinComb := [], idvPUtauk := [], useApproxFun := false
    coeffPUtkplus1 := (zero, zero), coeffF := (zero, zero), coeffG := (zero, zero)
    coeffLinCombB := zero, coeffPUtaukB := zero, lbAcc := br, ubAcc := br, lbNonacc := br
    ubNonacc := br }

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
