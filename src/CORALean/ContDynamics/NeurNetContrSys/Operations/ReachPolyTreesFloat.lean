module

public import CORALean.ContDynamics.NeurNetContrSys.Operations.AugmentTree
public import CORALean.ContDynamics.NeurNetContrSys.Operations.ControlNetEnclosePoly
public import CORALean.ContDynamics.NeurNetContrSys.Operations.ReachNonlinPolyFloat
public import CORALean.ContDynamics.NonlinearSys.Operations.DynModelFloat
public import CORALean.ContSet.PolyZonotope.Float.Operations.AppendImage
public import CORALean.ContSet.PolyZonotope.Float.Operations.Construct
public import CORALean.ContSet.PolyZonotope.Float.Operations.Materialise
public import CORALean.ContSet.PolyZonotope.Float.Operations.NonzeroIndepGens
public import CORALean.ContDynamics.Reach.Operations.Periods
public import CORALean.Global.StepOf

@[expose] public section

/-!
# The closed loop on polynomial zonotopes of a plant given by trees and a controller by its layers

What `neurNetContrSys.reachPoly` of the oracle evaluates: `reachClosedLoopPolyFloat` at the model of
the augmented trees (`dynModelFloat`, which refuses a box off the domain of an operation), over
steps whose sizes add up to the period and to the horizon exactly (`Reach.periods`). The joint set
`R̂(tᵢ) ← R(tᵢ) × Y` of [1, Alg. 2] is CORA.cpp's `NeuralNetwork::evaluate_with_input`: the
network's image under the state set over the same factors, then CORA's constructor and the zero
independent generators dropped.

## Inputs
* `p` – tuning of the elementary functions
* `f` – trees of the plant's components
* `N` – controller
* `U_ext` – external input zonotope
* `dt` – control period
* `tFinal` – horizon
* `Δts` – step sizes of a whole period
* `last` – step sizes of the rest of the horizon
* `η` – Taylor order
* `ρ` – zonotope order
* `enlarge` – enlargement of the error, CORA's `1.1`
* `fuel` – iteration bound of each step's loop
* `order` – the order of equal exponent columns (CORA's hash order)
* `tensor3` – `errorOrder` and `intermediateOrder` of tensor order 3, none for tensor order 2
* `X₀` – initial polynomial zonotope

## Output
* the sets over and at the end of every step, a list per control period, or none

## References
* [1] [N. Kochdumper, C. Schilling, M. Althoff and S. Bak. "Open- and Closed-Loop Neural Network
      Verification using Polynomial Zonotopes". arXiv preprint arXiv:2207.02715,
      2022.](../../../../../references/2022/kochdumper-arxiv-nn-polyzono.md)
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   23-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m e : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The joint set `R̂(tᵢ) ← R(tᵢ) × Y` of the state set and the network's image, in the
constructor's normal form. A `ControlNet` never gives `none`: its image keeps the generators. -/
@[step_of NeurNetContrSys.reachPolyTreesFloat]
def NeurNetContrSys.step_jointPoly (N : ControlNet 𝕋 n m)
    (order : ℕ → Array (Array ℕ) → Array ℕ) (X : PolyZonotope (Vec 𝕋 n)) :
    Option (PolyZonotope (Vec 𝕋 (n + m))) :=
  (X.appendImage (N.enclosePoly X)).map fun J =>
    (J.construct order).nonzeroIndepGens.materialise


-- =====================================  MAIN DEFINITION  ====================================== --

def NeurNetContrSys.reachPolyTreesFloat (p : ℕ) (f : Fin n → DynExpr 𝕋) (N : ControlNet 𝕋 n m)
    (U_ext : Zonotope (Vec 𝕋 e)) (dt tFinal : ℚ) (Δts last : List 𝕋) (η ρ : ℕ) (enlarge : 𝕋)
    (fuel : ℕ) (order : ℕ → Array (Array ℕ) → Array ℕ) (tensor3 : Option (ℕ × ℕ))
    (X₀ : PolyZonotope (Vec 𝕋 n)) :
    Option (List (List (PolyZonotope (Vec 𝕋 n) × PolyZonotope (Vec 𝕋 n)))) := do
  let fm := NonlinearSys.dynModelFloat p (n + m) e (NeurNetContrSys.augmentTree f m)
  let Δtss ← Reach.periods dt tFinal Δts last                       -- one list per period
  fm.reachClosedLoopPolyFloat (NeurNetContrSys.step_jointPoly N order) U_ext η ρ enlarge fuel order
    tensor3 Δtss X₀

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
