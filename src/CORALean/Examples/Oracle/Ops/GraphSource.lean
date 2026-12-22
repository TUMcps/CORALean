import CORALean.NN.Definitions.GraphNetFloat
import CORALean.Examples.Oracle.Ops.OpCommon
import CORALean.Examples.Oracle.Codec

/-!
# The sources and residuals of a layer on the wire

CORA.cpp's index of an earlier output: `-1` the input, `j` the output of layer `j`. A layer's
`source` is by default the layer before it; its `residuals` are objects of a `source` and a map `R`,
the identity without one. Shared by the ops on networks with skip connections.

## Inputs
* `op` – the op, for the messages
* `Γ` – the outputs so far, the latest first
* `k` – the layer
* `j` – the layer's or the residual's object

## Output
* the places of the outputs read, with the residuals' maps
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The `source` of `j`, CORA.cpp's index, by default the layer before `k`. -/
private def aux_index (op : String) (j : Json) (k : ℕ) : Except String Int :=
  match fieldOpt j "source" with
  | none => pure ((k : Int) - 1)
  | some v => match v.getInt? with
    | .ok s => pure s
    | .error _ => throw s!"{op}: `source` is an integer"


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The place in `Γ` of the source that the object `j` of layer `k` names. -/
def graphSource (op : String) (Γ : List ℕ) (k : ℕ) (j : Json) : Except String (Fin Γ.length) := do
  let s ← aux_index op j k
  let p := (k : Int) - 1 - s
  if h : 0 ≤ p ∧ p.toNat < Γ.length then pure ⟨p.toNat, h.2⟩
  else throw s!"{op}: layer {k} reads `source` {s}, which is not an earlier output"

/-- The residuals of the object `layer`, layer `k` with `m` outputs. -/
def graphResiduals (op : String) (Γ : List ℕ) (k m : ℕ) (layer : Json) (dops : DtypeOps 𝕋) :
    Except String (List (GraphResidual 𝕋 Γ m)) := do
  if (fieldOpt layer "residuals").isNone then return []
  (← arrField layer "residuals").toList.mapM fun j => do
    checkFields op j ["source", "R"]
    let src ← graphSource op Γ k j
    match fieldOpt j "R" with
    | some rj =>
      let ⟨r, R⟩ ← parseMatColsFixed dops.readExact (Γ.get src) rj
      if h : r = m then pure ⟨src, h ▸ R⟩
      else throw s!"{op}: a residual of layer {k} maps to {r}, not {m}"
    | none =>
      if Γ.get src = m then
        pure ⟨src, fun i l => if i.1 = l.1 then FloatOps.one else FloatOps.zero⟩
      else throw s!"{op}: a residual of layer {k} without `R` needs {m} entries"

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
