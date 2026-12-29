module

public import CORALean.ContDynamics.NonlinDASys.Operations.NewtonTestFloat
public import CORALean.ContDynamics.NonlinearSys.Operations.DynModelFloat

@[expose] public section

/-!
# `NonlinDASys.newtonTestTrees`, the Newton test of a system of expression trees

`NonlinDASys.newtonTestFloat` for `f(·, u₀) = 0`, `f` given by its trees: the ranges are those of
`NonlinearSys.dynModelFloat`, and its check `dom` must accept the two boxes that the test reads, the
center and `c ± r`. For the steady state of a differential-algebraic system the variables are the
stacked `(x, y)` and the components the stacked `(f, g)`.

## Inputs
* `p` – the tuning of the elementary functions
* `f` – the tree of each component, over the variables and the input
* `u₀` – value at which the input is held
* `c` – center of the box
* `r` – radius of the box
* `hint` – approximate inverse of the Jacobian at the center, if known

## Output
* true when the box `c ± r` is proved to hold exactly one zero
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   29-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {k m : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Whether `f(·, u₀)` passes the Newton test on `c ± r`, its trees smooth there. -/
def NonlinDASys.newtonTestTrees (p : ℕ) (f : Fin k → DynExpr 𝕋) (u₀ : Vec 𝕋 m) (c : Vec 𝕋 k)
    (r : 𝕋) (hint : Option (Mat 𝕋 k k) := none) : Bool :=
  let M := NonlinearSys.dynModelFloat p k m f
  let U : Interval (Vec 𝕋 m) := Interval.point u₀
  -- the two boxes that the test reads
  M.dom (Interval.point c) U && M.dom ⟨fun i => subDown (c i) r, fun i => addUp (c i) r⟩ U &&
    NonlinDASys.newtonTestFloat (fun X => M.f X U) (fun X => M.jacX X U) c r hint

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
