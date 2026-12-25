import CORALean.NN.Operations.NamedNetCombineVerdicts
import CORALean.NN.Operations.SetBasedNetChunksVerdict
import CORALean.Examples.Oracle.Ops.Binary32
import CORALean.Examples.Oracle.Ops.GraphSource
import CORALean.Examples.Oracle.Ops.OpCommon
import CORALean.Examples.Oracle.Codec

/-!
# The ops `neuralNetwork.evaluatePoint`, `isCounterexample` and `combineVerdicts`

A graph network whose activations are names: a layer is `W`, `b`, `source`, `residuals` as in
`neuralNetwork.evaluateGraph` and `activation`, one of `identity`, `relu`, `sigmoid`, `tanh`, `exp`,
`sin`, `cos`, `reciprocal` (`1 / max(t, 1)`), `square`, `cube`, `sign`, `floor` and `product` (the
halves' product, then zeros). `evaluatePoint` gives its outputs at `x` as a box
(`NamedNet.evaluateBox_encloses`), one point at nearest. `isCounterexample` checks that `x` lies in
the box of a case and its output in a polytope of that case (`NamedNet.violatesAt_sound`).
`combineVerdicts` is the verdict of `verify` from the answers of its steps and their chunks
(`NamedNet.combineVerdicts_sound`, `SetBasedNet.chunksVerdict_verified`).

## Inputs
* `dops` – dtype operations
* `req` – request

## Output
* the response fields, or an error message
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The activation of layer `k` with `m` outputs. -/
private def aux_act (op : String) (k m : ℕ) (j : Json) :
    Except String (Σ m' : ℕ, PLift (m' = m) × NamedAct m') :=
  let named (f : ActivationName) := pure ⟨m, ⟨rfl⟩, .elementwise fun _ => f⟩
  let guarded (f : GuardedName) := pure ⟨m, ⟨rfl⟩, .guarded fun _ => f⟩
  match (fieldOpt j "activation").bind (·.getStr?.toOption) with
  | none | some "identity" => named .identity
  | some "relu" => named .relu
  | some "sigmoid" => named .sigmoid
  | some "tanh" => named .tanh
  | some "exp" => named .exp
  | some "sin" => named .sin
  | some "cos" => named .cos
  | some "reciprocal" => named .reciprocal
  | some "square" => named .square
  | some "cube" => named .cube
  | some "sign" => named .sign
  | some "floor" => named .floor
  -- the activations of CORA.cpp's further layers, three of them with a domain
  | some "inverse" => guarded .inverse
  | some "softplus" => guarded .softplus
  | some "root" => guarded .root
  | some "inv_sqrt_root" => guarded .invSqrtRoot
  -- the product of the halves
  | some "product" =>
    if h : m % 2 = 0 then pure ⟨m / 2 + m / 2, ⟨by omega⟩, .product (m / 2)⟩
    else throw s!"{op}: the product of layer {k} needs an even width, not {m}"
  | some a => throw s!"{op}: the activation `{a}` of layer {k} is not served"

/-- The layers from the `k`-th on, after the outputs `Γ`. -/
private def aux_build (dops : DtypeOps 𝕋) (op : String) :
    (Γ : List ℕ) → ℕ → List Json → Except String (Σ k, NamedNet 𝕋 Γ k)
  | [], _, _ => throw s!"{op}: no input"
  | m :: _, _, [] => pure ⟨m, .done⟩
  | Γ, k, layer :: rest => do
    checkFields op layer ["W", "b", "source", "residuals", "activation"]
    let src ← graphSource op Γ k layer
    let ⟨m, W⟩ ← parseMatColsFixed dops.readExact (Γ.get src) (← field layer "W")
    let b ← parseVecFixed dops.readExact m (← field layer "b")
    let rs ← graphResiduals op Γ k m layer dops
    -- the activation at its own width, the layer's data carried over
    let ⟨m', ⟨h⟩, act⟩ ← aux_act op k m layer
    let ⟨k', tail⟩ ← aux_build dops op (m' :: Γ) (k + 1) rest
    pure ⟨k', .layer ⟨src, h ▸ W, h ▸ b, h ▸ rs, act⟩ tail⟩

/-- The reduction depth `k` of the request, `12` if absent (exponentials up to `2 ^ 11`). -/
private def aux_depth (req : Json) : Except String ℕ :=
  if (fieldOpt req "k").isSome then natField req "k" else pure 12

/-- A property: a box per case, and the unsafe polytopes with their cases. -/
private structure aux_Property (𝕋 : Type) (n k : ℕ) where
  lo : List (Vec 𝕋 n)
  hi : List (Vec 𝕋 n)
  P : ℕ
  K : ℕ
  A : Fin P → Mat 𝕋 K k
  b : Fin P → Vec 𝕋 K
  pc : Fin P → ℕ

/-- The property of the request: `lo`, `hi`, `A`, `b`, `K`, `cases`. -/
private def aux_property (dops : DtypeOps 𝕋) (op : String) (n k : ℕ) (req : Json) :
    Except String (aux_Property 𝕋 n k) := do
  -- the boxes, one row per case
  let ⟨c, lo⟩ ← parseMatColsFixed dops.readExact n (← field req "lo")
  let ⟨c', hi⟩ ← parseMatColsFixed dops.readExact n (← field req "hi")
  if c ≠ c' then throw s!"{op}: `lo` and `hi` need one row per case each"
  -- the polytopes
  let K ← natField req "K"
  let ⟨r, A⟩ ← parseMatColsFixed dops.readExact k (← field req "A")
  let b ← parseVecFixed dops.readExact r (← field req "b")
  let cases ← natArrField req "cases"
  if K = 0 ∨ r ≠ cases.size * K then
    throw s!"{op}: `A` needs `K` > 0 rows for each of the {cases.size} polytopes of `cases`"
  -- rows `p K, …, p K + K - 1` are polytope `p`'s
  let row {α : Type} (v : Fin r → α) (d : α) (p : Fin cases.size) (i : Fin K) : α :=
    if h : p.val * K + i.val < r then v ⟨_, h⟩ else d
  pure ⟨List.ofFn lo, List.ofFn hi, cases.size, K, row A fun _ => FloatOps.zero,
    row b FloatOps.zero, fun p => cases[p]⟩

/-- The answer of a step or of a chunk: `status`, for `sat` with the point `x`. -/
private def aux_answer (dops : DtypeOps 𝕋) (op : String) (n : ℕ) (fields : List String) (s : Json) :
    Except String (CrownBab.Verdict (Vec 𝕋 n)) := do
  checkFields op s fields
  match ← strField s "status" with
  | "unsat" => pure .verified
  | "unknown" => pure .unknown
  | "sat" =>
    let x ← parseVecFixed dops.readExact n (← field s "x")
    -- the rounding of the point first, for its error
    for i in List.finRange n do
      let _ ← toBinary32 dops "nearest" (x i)
    pure (.falsified x)
  | s => throw s!"{op}: the answer `{s}` is not `sat`, `unsat` or `unknown`"


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The box of the outputs of the network of `layers` at `x`. -/
def evaluatePointOp (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  let op := "evaluatePoint"
  checkFields op req ["layers", "x", "k"]
  let ⟨n, x⟩ ← parseVecDyn dops.readExact (← field req "x")
  let ⟨_, G⟩ ← aux_build dops op [n] 0 (← arrField req "layers").toList
  match G.evaluateBox (← aux_depth req) (Interval.point x) with
  | some Y => pure [("Y", printIntervalVec dops.showExact Y.materialise)]
  | none => throw s!"{op}: a neuron has no range (an exponential's argument above `2 ^ k / 2`, or \
      a guarded activation outside its domain)"

/-- Whether `x` is a counterexample of the property: it lies in the box `lo`, `hi` of a case (rows,
one per case) and its output in a polytope of that case (`K` rows of `A y ≤ b` each, `cases`). -/
def isCounterexampleOp (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  let op := "isCounterexample"
  checkFields op req ["layers", "x", "k", "lo", "hi", "A", "b", "K", "cases"]
  let ⟨n, x⟩ ← parseVecDyn dops.readExact (← field req "x")
  let ⟨k, G⟩ ← aux_build dops op [n] 0 (← arrField req "layers").toList
  let S ← aux_property dops op n k req
  let found := G.violatesAt (← aux_depth req) S.lo S.hi S.A S.b S.pc x
  pure [("value", Json.bool found)]

/-- The verdict of the answers `steps`, in their order: `status` (`sat` with the point `x`, `unsat`
or `unknown`) of the property that `isCounterexample` takes, or the `chunks` of a step, each with
its `cases` and its answer. -/
def combineVerdictsOp (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  let op := "combineVerdicts"
  checkFields op req ["layers", "k", "lo", "hi", "A", "b", "K", "cases", "steps"]
  let L ← parseMatDyn dops.readExact (← field req "lo")
  let ⟨k, G⟩ ← aux_build dops op [L.c] 0 (← arrField req "layers").toList
  let S ← aux_property dops op L.c k req
  let steps ← (← arrField req "steps").toList.mapM fun s => do
    if (fieldOpt s "chunks").isNone then aux_answer dops op L.c ["status", "x"] s else
      checkFields op s ["chunks"]
      let chunks ← (← arrField s "chunks").toList.mapM fun c => do
        pure ((← natArrField c "cases").toList, ← aux_answer dops op L.c ["cases", "status", "x"] c)
      pure (SetBasedNet.chunksVerdict S.lo.length chunks)
  pure <| match G.combineVerdicts (← aux_depth req) (roundings32 dops).near S.lo S.hi S.A S.b S.pc
      steps with
  | .verified => [("status", Json.str "unsat")]
  | .falsified x => [("status", Json.str "sat"), ("x", printVec dops.showExact x)]
  | .unknown => [("status", Json.str "unknown")]

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
