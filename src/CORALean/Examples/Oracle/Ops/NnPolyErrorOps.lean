import CORALean.NN.Layers.Operations.PolyErrorFit
import CORALean.Global.LinProg.Certify.Operations.Basic
import CORALean.Examples.Oracle.Ops.OpCommon
import CORALean.Examples.Oracle.Codec

/-!
# The op `nnLayer.polyError`: the error of a fitted polynomial

`polyErrorFit` per neuron: the fit (`coeffs`, one row per neuron, the constant first) over
`[l, u]`, recentered, with its error radius `d`, as the layer `poly` of `evaluatePolyZonotope`
takes them; sound for any fit by `polyErrorFit_encloses`.

## Inputs
* `dops` – dtype operations
* `req` – request

## Output
* the op's reply
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `nnLayer.polyError`: the recentered coefficients and the radius of every neuron. -/
def polyErrorOp (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  let op := "polyError"
  checkFields op req ["activation", "coeffs", "l", "u", "cells", "k"]
  let f : ActivationName ← match ← strField req "activation" with
    | "relu" => pure .relu
    | "sigmoid" => pure .sigmoid
    | "tanh" => pure .tanh
    | a => throw s!"{op}: `activation` must be relu, sigmoid or tanh, not `{a}`"
  let ⟨n, l⟩ ← parseVecDyn dops.readExact (← field req "l")
  let u ← parseVecFixed dops.readExact n (← field req "u")
  let ⟨K, C⟩ ← parseMatRowsFixed dops.readExact n (← field req "coeffs")
  let cells := (natField req "cells").toOption.getD 1024
  let k := (natField req "k").toOption.getD 26
  if cells > 1000000 then throw s!"{op}: at most 1000000 `cells`"
  if hK : K = 0 then throw s!"{op}: `coeffs` needs at least one column"
  else
    let rows ← (Array.ofFnM fun i : Fin n => do
      let c : Fin (K - 1 + 1) → _ := fun j => C i ⟨j, by omega⟩
      -- a NaN or an infinity is refused, in the request and in the reply
      let finite := LinProg.isFiniteBound
      if !(finite (l i) && finite (u i) && FloatOps.le (l i) (u i) &&
          (List.finRange (K - 1 + 1)).all fun j => finite (c j)) then
        throw s!"{op}: `l <= u` and finite numbers, at neuron {i.1}"
      let some (c', d) := polyErrorFit f k cells c (l i) (u i)
        | throw s!"{op}: no error bound at neuron {i.1}"
      if !(finite d && (List.finRange (K - 1 + 1)).all fun j => finite (c' j)) then
        throw s!"{op}: the error bound of neuron {i.1} is not finite"
      pure (c', d) : Except String _)
    if h : rows.size = n then
      let C' : Mat _ n (K - 1 + 1) := fun i j => (rows[i.1]'(by omega)).1 j
      let D : Vec _ n := fun i => (rows[i.1]'(by omega)).2
      pure [("coeffs", printMat dops.showExact C'), ("d", printVec dops.showExact D)]
    else throw s!"{op}: a neuron is missing"

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
