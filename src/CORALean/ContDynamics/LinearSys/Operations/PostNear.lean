module

public import CORALean.ContDynamics.LinearSys.Definitions.ReachStepNear
public import CORALean.ContSet.Conversion.Float.Operations.Interval_to_ZonotopeWithError
public import CORALean.ContSet.Conversion.Float.Operations.Zonotope_to_Interval
public import CORALean.ContSet.Zonotope.Float.Operations.MtimesNear
public import CORALean.ContSet.Zonotope.Float.Operations.Point
public import CORALean.ContSet.Zonotope.Float.Operations.WithoutError

@[expose] public section

/-!
# A later step of the reachable set in CORA.cpp's order

`post` of CORA.cpp: the homogeneous sets mapped by `e` and shifted by the constant part, the input
solution mapped and added. `standard` reduces the sums to the order `ρ`; the wrapping-free
algorithm shifts by the center of the constant part, adds the rest to the box and maps that rest
for the next step, which CORA.cpp omits.

## Inputs
* `e` – stored exponential of the step
* `E` – enclosure of the exponential
* `ρ` – zonotope order
* `wf` – whether the algorithm is wrapping-free
* `st` – state of the previous step

## Output
* sets of the step and the state
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The sets of the next step and its state. -/
def LinearSys.postNear (e : Mat 𝕋 n n) (E : Interval (Mat 𝕋 n n)) (ρ : ℕ) (wf : Bool)
    (st : LinearSys.ReachStateNear 𝕋 n) : LinearSys.ReachStepNear 𝕋 n :=
  let aux := Zonotope.mtimesNear e E st.aux
  let eh := Zonotope.mtimesNear e E st.hom
  let et := Zonotope.mtimesNear e E st.homTp
  let c := st.trans.c
  let next : LinearSys.ReachStateNear 𝕋 n :=
    if wf then
      let B := (((Zonotope.withoutError st.par).interval.plus (Zonotope.withoutError
          aux).interval).plus
        (Zonotope.withoutError st.trans).interval)
      let I := (st.par.I_error.plus aux.I_error).plus st.trans.I_error
      ⟨Plus.plus eh (Zonotope.point c), Plus.plus et (Zonotope.point c), aux,
        Interval.zonotopeWithError ⟨fun i => subDown (B.inf i) (c i), fun i => subUp (B.sup i)
            (c i)⟩ I,
        Plus.plus (Zonotope.mtimesNear e E { st.trans with c := fun _ => zero }) (Zonotope.point c)⟩
    else ⟨Reduce.reduce (Plus.plus eh st.trans) ρ, Reduce.reduce (Plus.plus et st.trans) ρ, aux,
      Reduce.reduce (Plus.plus st.par aux) ρ, st.trans⟩
  ⟨Plus.plus next.hom next.par, Plus.plus next.homTp next.par, next⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
