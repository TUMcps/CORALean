module

public import CORALean.ContDynamics.NonlinDASys.Operations.AlgModel
public import CORALean.ContDynamics.NonlinearSys.Operations.HessRemainder

@[expose] public section

/-!
# The bound of the algebraic variables about their linearization

With `y = y✱ - S (x - x✱) + w` the constraint is `G(x, w, u) = g(x, y, u) = 0`, so on a solution
`w = w - N G(x, w, u)` for any matrix `N`: Krawczyk's operator, whose slope `I - N ∂g/∂y` is small.
`algModel` is the model of `(f - M g, -N g)` over the states `(x, w)`, and `algBoundFloat` reads the
second-order enclosure of `w - N G` off it over a box, about `(x✱, 0)` with the slope `-I` in `w`.

## Inputs
* `fm` – float model of `(f, g)` over `(x, y)`
* `P` – point and matrices of the linearization
* `us` – expansion point of the input
* `X` – box of the states
* `W` – box of `w`
* `U` – box of the inputs

## Output
* a box of `w`, or none where the model does not hold on the boxes
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n p m : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The box joined with a point. -/
@[step_of NonlinDASys.algBoundFloat]
def NonlinDASys.step_joinPoint {k : ℕ} (X : Interval (Vec 𝕋 k)) (c : Vec 𝕋 k) :
    Interval (Vec 𝕋 k) :=
  ⟨fun i => minimum (X.inf i) (c i), fun i => maximum (X.sup i) (c i)⟩

/-- The slope the operator is expanded with: `-I` on `w`, zero elsewhere. -/
@[step_of NonlinDASys.algBoundFloat]
def NonlinDASys.step_algSlope (n p : ℕ) : Mat 𝕋 (n + p) (n + p) := fun a b =>
  Fin.addCases (fun _ => zero) (fun i => if b = Fin.natAdd n i then neg one else zero) a


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The box of `w - N g(x, y✱ - S (x - x✱) + w, u)` over `X × W × U`, each joined with the
expansion point. -/
def NonlinDASys.algBoundFloat (fm : NonlinearSys.FloatHessModel 𝕋 (n + p) m)
    (P : NonlinDASys.LoopPoint 𝕋 n p) (us : Vec 𝕋 m) (X : Interval (Vec 𝕋 n))
    (W : Interval (Vec 𝕋 p)) (U : Interval (Vec 𝕋 m)) : Option (Interval (Vec 𝕋 p)) :=
  let fmA := NonlinDASys.algModel fm P
  let vs : Vec 𝕋 (n + p) := Fin.append P.xs fun _ => zero           -- (x✱, 0)
  let V := NonlinDASys.step_joinPoint (X.append W) vs |>.materialise
  let U' := NonlinDASys.step_joinPoint U us |>.materialise
  if fmA.dom (Interval.point vs) (Interval.point us) && fmA.dom V U' then
    let F := fmA.f (Interval.point vs) (Interval.point us)          -- -N g(x✱, y✱, u✱)
    let R := fmA.hessRemainder (NonlinDASys.step_algSlope n p) (fun _ _ => zero) vs us V U'
    let K := (Interval.plus F R).materialise
    some ⟨fun i => K.inf (Fin.natAdd n i), fun i => K.sup (Fin.natAdd n i)⟩
  else none

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
