module

public import CORALean.NN.Definitions.IntervalChainFloat
public import CORALean.ContSet.Interval.Float.Operations.Basic
public import CORALean.ContSet.Interval.Float.Operations.MatMul
public import CORALean.ContSet.Interval.Float.Operations.Point
public import CORALean.ContSet.Interval.Float.Operations.Materialise
public import CORALean.ContSet.Interval.Float.Operations.MaterialiseMat

@[expose] public section

/-!
# The Jacobians of a float interval chain at each activation

`IntervalChain.sensitivity` with the products kept: a forward pass places each layer's input in a
box, then `S ← S · Jᵢ` back from the output, and at each activation `S` is stored (CORA.cpp's
`ZonoNet::sensitivity`, whose sums and maxima of `|S|` order the error slots).

## Inputs
* none

## Output
* the box of the Jacobians in the inputs, and of those in the activations' inputs
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

def IntervalChain.sensitivityStack : ∀ {n k : ℕ}, IntervalChain 𝕋 n k → Interval (Vec 𝕋 n) →
    Interval (Mat 𝕋 k n) × List (Σ m, Interval (Mat 𝕋 k m))
  | _, _, .nil, _ => (Interval.point (diagonalBlock fun _ => one), [])
  | _, _, .linear W b rest, X =>
    -- the next layer's box, then its Jacobians through `W`
    let r := rest.sensitivityStack (Interval.plus (Interval.mtimes W X) ⟨b, b⟩).materialise
    ((Interval.matMul r.1 (Interval.point W)).materialiseMat, r.2)
  | n, _, .act σE σ'E rest, X =>
    let r := rest.sensitivityStack
      ⟨fun i => (σE ⟨X.inf i, X.sup i⟩).inf, fun i => (σE ⟨X.inf i, X.sup i⟩).sup⟩
    -- through the derivative's diagonal, stored for this activation
    let S := (Interval.matMul r.1
      ⟨diagonalBlock fun i => (σ'E ⟨X.inf i, X.sup i⟩).inf,
        diagonalBlock fun i => (σ'E ⟨X.inf i, X.sup i⟩).sup⟩).materialiseMat
    (S, ⟨n, S⟩ :: r.2)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
