module

public import CORALean.NN.Operations.EvaluateGraph
public import CORALean.ContSet.Zonotope.Float.Theorems.Basic

@[expose] public section

/-!
# A linear layer adds no generators

## Inputs
* `L` – the layer
* `X` – the input set

## Hypotheses
* `ha` – `L` has no activation
* `hr` – `L` has no residual inputs

## Conclusion
* the output set of `L` alone has as many generators as `X`
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem GraphNet.evaluateGraph_linear_h (L : GraphLayer 𝕋 [n] m) (X : Zonotope (Vec 𝕋 n))
    (ha : L.act = .identity) (hr : L.residuals = []) : -- --- CONCL ---
    ((GraphNet.layer L .done).evaluateGraph X).h = X.h := by -- --- PROOF ---
  obtain ⟨src, W, b, res, act⟩ := L
  subst ha hr
  obtain ⟨i, hi⟩ := src
  have h0 : i = 0 := by simpa using hi
  subst h0
  simp [GraphNet.evaluateGraph, GraphNet.step_run, GraphNet.step_activate, GraphNet.step_linear,
    GraphNet.step_padRows, Zonotope.materialise_eq, Zonotope.plus, Zonotope.mtimes,
    Zonotope.point, GraphEnv.cons]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
