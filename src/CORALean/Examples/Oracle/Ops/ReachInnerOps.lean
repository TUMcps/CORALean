import CORALean.ContDynamics.LinearSys.Operations.ReachInnerCora
import CORALean.Examples.Oracle.Ops.OpCommon
import CORALean.Examples.Oracle.Ops.SetCodec

/-!
# `linearSys.reachInner`: CORA.cpp's inner reachable sets of a linear system

`LinearSys.reachInnerCora` of `X0`, from the matrix exponential `eAt` (`e^{AΔt}`) and the integral
`T` of `e^{As}` over a step (both the backend's exponential), the input matrix `B` and the input set
`U` (none for no input), the output matrix `C` (none: the states are the outputs), the order and
the number of steps: the sets at the step times. At `nearest` only: the sets are CORA.cpp's in its
order.

## Inputs
* `dops` – dtype operations
* `req` – request

## Output
* the response fields, or an error message
-/

-- Authors:       Claude Opus 5.5
-- Written:       17-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float FloatOps
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A matrix of the wire with `c` columns and `r` rows. -/
private def aux_matInner (dops : DtypeOps 𝕋) (r c : Nat) (name : String) (j : Json) :
    Except String (Mat 𝕋 r c) := do
  let ⟨r', M⟩ ← parseMatColsFixed dops.readExact c j
  if hr : r' = r then pure (hr ▸ M) else throw s!"`{name}` has {r'} rows, expected {r}"

/-- The sets of a list, each as `Z`. -/
private def aux_setsInner (dops : DtypeOps 𝕋) {p : Nat} (L : List (Zonotope (Vec 𝕋 p))) : Json :=
  Json.arr (L.toArray.map fun Z => Json.mkObj [("Z", printZonotope dops.showExact Z)])


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `linearSys.reachInner`: `LinearSys.reachInnerCora`, the sets at the times `0, Δt, …, kΔt`. -/
def handleReachInner (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  -- the guaranteed dtypes are refused, the fields are the sets, the matrices and the counts
  dops.requireUnguaranteed "reachInner"
  checkFields "reachInner" req ["X0", "eAt", "T", "B", "U", "C", "order", "steps"]
  let dz ← parseZonotope dops.readExact (← field req "X0")
  let n := dz.n
  let eAt ← aux_matInner dops n n "eAt" (← field req "eAt")
  let T ← aux_matInner dops n n "T" (← field req "T")
  let ρ ← natField req "order"
  let k ← natField req "steps"
  -- the input matrix and set, when the request has an input set
  let inp ← match fieldOpt req "U" with
    | none => pure (⟨0, fun _ _ => zero, none⟩ : Σ m : Nat, Mat 𝕋 n m × Option (Zonotope (Vec 𝕋 m)))
    | some jU => do
      let dU ← parseZonotope dops.readExact jU
      let B ← aux_matInner dops n dU.n "B" (← field req "B")
      pure ⟨dU.n, B, some dU.Z⟩
  -- the outputs, or the states without an output matrix
  match fieldOpt req "C" with
  | none => pure [("sets", aux_setsInner dops
      (LinearSys.reachInnerStatesCora dz.Z eAt T inp.2.1 inp.2.2 ρ k))]
  | some jC => do
    let ⟨_, C⟩ ← parseMatColsFixed dops.readExact n jC
    pure [("sets", aux_setsInner dops
      (LinearSys.reachInnerCora dz.Z eAt T inp.2.1 inp.2.2 C ρ k))]

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
