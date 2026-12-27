import CORALean.NN.Operations.VerifyFloat
import CORALean.NN.Operations.ActNetEnclosures
import CORALean.NN.Operations.ActNetCrownBounding
import CORALean.Global.Float.Exp
import CORALean.Global.Float.Hyperbolic
import CORALean.NN.Operations.VerifyCrownBab
import CORALean.NN.Operations.VerifyReluBab
import CORALean.NN.Operations.VerifyHeuristicFloat
import CORALean.NN.Operations.VerifyPgdFloat
import CORALean.NN.Operations.ReluLayerEnclosures
import CORALean.NN.Operations.ReluLayerSlotWeights
import CORALean.NN.Operations.ReluChainOfReluLayers
import CORALean.NN.Operations.ReluChainSlopeGradientFloat
import CORALean.NN.Operations.ReluLayerInputGenerators
import CORALean.NN.Operations.ReluLayerListedSplits
import CORALean.NN.Operations.SetBasedNetScoreSplits
import CORALean.NN.Operations.SetBasedNetZonotopeBounding
import CORALean.NN.Operations.SetBasedNetDropEmpty
import CORALean.NN.Operations.SetBasedNetCrownBounding
import CORALean.NN.Operations.ReluGraphLayers
import CORALean.Examples.Oracle.Ops.Binary32
import CORALean.Examples.Oracle.Ops.GraphSource
import CORALean.Examples.Oracle.Ops.OpCommon
import CORALean.Examples.Oracle.Ops.StlCodec
import CORALean.Examples.Oracle.Codec

/-!
# The set-based verification of a ReLU chain: CORA.cpp's verify at round-to-nearest

`neuralNetwork.verifyZonotack` is `Float.SetBasedNet.verify` on CORA.cpp's layers `{W, b,
activation}` (`relu` or `identity`), a chain or, where one names its `source` or `residuals`, the
graph's `ReluGraph.layers`. The boxes `lo`, `hi` are rows (one per case), the polytopes `K` rows
each of `A`, `b` with their `cases`; the splits a score's or `split_choices`. At a sound dtype
`unsat` is `verify_encloseChain_verified`'s or `verify_crownBounding_verified`'s, on a graph their
`..._graph_verified` (`step_requireProvedVerify`). `neuralNetwork.verifyCrownBab` is
`SetBasedNet.verifyCrownBab`, `neuralNetwork.verifyReluBab` `SetBasedNet.verifyReluBab`,
`neuralNetwork.verifyHeuristic` `SetBasedNet.computeHeuristic`.

## Inputs
* `dops` – dtype operations
* `req` – request

## Output
* the verdict (`status`, with `x`, `y` for `sat`), the batches and the counts; the scores
-/

-- Authors:       Claude Opus 5.5, Claude Opus 5.6, Claude Sonnet 5.6
-- Written:       03-December-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float
open Lean (Json fromJson?)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The gate of `verifyZonotack`: at a guaranteed dtype its `unsat` leaves every output a row above
`b + margin`, which leaves the polytopes only for a margin of at least zero;
`check-axioms.lean` requires the theorems. -/
@[step_of verifyZonotackOp]
def step_requireProvedVerify (dops : DtypeOps 𝕋) (op : String) (margin : 𝕋) :
    Except String Unit :=
  if dops.guaranteed && !FloatOps.le FloatOps.zero margin then
    throw s!"{op}: at the guaranteed dtype `{dops.label}` the `verified_margin` must be at least \
      zero, else `unsat` does not keep the outputs out of the polytopes; use dtype `nearest`"
  else pure ()


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The layers of the request, each reading the outputs of the one before (`n` inputs first);
the chain's output dimension. -/
private def aux_layers (dops : DtypeOps 𝕋) :
    ℕ → List Json → Except String (List (Float.ReluLayer 𝕋) × ℕ)
  | n, [] => pure ([], n)
  | n, layer :: rest => do
    checkFields "layer" layer ["W", "b", "activation"]
    let ⟨m, W⟩ ← parseMatColsFixed dops.readExact n (← field layer "W")
    let b ← parseVecFixed dops.readExact m (← field layer "b")
    let relu ← match ← strField layer "activation" with
      | "relu" => pure true
      | "identity" => pure false
      | a => throw s!"verifyZonotack: a layer's `activation` must be relu or identity, not `{a}`"
    let (tail, k) ← aux_layers dops m rest
    pure ({ m, c := n, W, b, relu } :: tail, k)

/-- The layers from the `k`-th on, after the outputs `Γ`, as a graph: `source` and `residuals`
as in `evaluateGraph`. -/
private def aux_graph (dops : DtypeOps 𝕋) (op : String) :
    (Γ : List ℕ) → ℕ → List Json → Except String (Σ k, ReluGraph 𝕋 Γ k)
  | [], _, _ => throw s!"{op}: no input"
  | m :: _, _, [] => pure ⟨m, .done⟩
  | Γ, k, layer :: rest => do
    checkFields "layer" layer ["W", "b", "activation", "source", "residuals"]
    let src ← graphSource op Γ k layer
    let ⟨m, W⟩ ← parseMatColsFixed dops.readExact (Γ.get src) (← field layer "W")
    let b ← parseVecFixed dops.readExact m (← field layer "b")
    let rs ← graphResiduals op Γ k m layer dops
    let relu ← match ← strField layer "activation" with
      | "relu" => pure true
      | "identity" => pure false
      | a => throw s!"{op}: a layer's `activation` must be relu or identity, not `{a}`"
    let ⟨k', tail⟩ ← aux_graph dops op (m :: Γ) (k + 1) rest
    pure ⟨k', .layer ⟨src, W, b, rs, relu⟩ tail⟩

/-- The list of layers of a request with `n` inputs: the layers as they are, or, where one has a
`source` or `residuals`, those of the graph (`ReluGraph.layers`). -/
private def aux_network (dops : DtypeOps 𝕋) (op : String) (n : ℕ) (layers : List Json) :
    Except String (List (Float.ReluLayer 𝕋)) := do
  if layers.any fun l => (fieldOpt l "source").isSome || (fieldOpt l "residuals").isSome then
    return (← aux_graph dops op [n] 0 layers).2.layers
  pure (← aux_layers dops n layers).1

/-- The entries that a layer carries on: its own neurons come after them, so neuron `i` of the
request is entry `aux_carried L + i`. -/
private def aux_carried (L : Float.ReluLayer 𝕋) : ℕ := (List.finRange L.m).countP L.pass

/-- `aux_carried` per ReLU layer. -/
private def aux_offsets (layers : List (Float.ReluLayer 𝕋)) : Array ℕ :=
  ((layers.filter (·.relu)).map aux_carried).toArray

/-- The chain at a point of dimension `d`: `W x + b`, then `max(x, 0)` after a ReLU. -/
private def aux_point : List (Float.ReluLayer 𝕋) → (Σ d, Vector 𝕋 d) → Option (Σ d, Vector 𝕋 d)
  | [], s => some s
  | L :: rest, ⟨d, x⟩ =>
    if h : d = L.c then
      let x' : Vector 𝕋 L.c := h ▸ x
      aux_point rest ⟨L.m, Vector.ofFn fun i =>
        let z := FloatOps.addUp (dotUp (L.W i) fun j => x'.get j) (L.b i)
        if L.relu && !L.pass i then
          (if FloatOps.ltStrict FloatOps.zero z then z else FloatOps.zero) else z⟩
    else none

/-- The rows of the matrix `j` as vectors of length `n`, checked. -/
private def aux_matrix (dops : DtypeOps 𝕋) (name : String) (n : ℕ) (j : Json) :
    Except String (List (Vec 𝕋 n)) := do
  let d ← parseMatDyn dops.readExact j
  if d.c ≠ n then throw s!"verifyZonotack: `{name}` has {d.c} columns, not the input's {n}"
  pure ((List.finRange d.r).map fun i =>
    let v : Vector 𝕋 d.c := Vector.ofFn (d.M i)
    fun j : Fin n => if h : j.val < d.c then v.get ⟨j.val, h⟩ else FloatOps.zero)

/-- The boxes of the request, one per case. -/
private def aux_boxes (dops : DtypeOps 𝕋) (op : String) (req : Json) :
    Except String (Σ n, List (Vec 𝕋 n) × List (Vec 𝕋 n)) := do
  let ld ← parseMatDyn dops.readExact (← field req "lo")
  let n := ld.c
  let lo ← aux_matrix dops "lo" n (← field req "lo")
  let hi ← aux_matrix dops "hi" n (← field req "hi")
  if lo.length ≠ hi.length then throw s!"{op}: `lo` and `hi` need one row per case each"
  pure ⟨n, lo, hi⟩

/-- The `P` polytopes of the request on `k` outputs, `K p` rows of polytope `p`, with their
cases. -/
private structure VerifyPolytopes (𝕋 : Type) (k : ℕ) where
  P : ℕ
  K : Fin P → ℕ
  A : (p : Fin P) → Mat 𝕋 (K p) k
  b : (p : Fin P) → Vec 𝕋 (K p)
  pc : Fin P → ℕ

/-- The polytopes of the request, their cases among the `boxes` boxes; `K` is one number for every
polytope or a list of a number each. -/
private def aux_polytopes (dops : DtypeOps 𝕋) (op : String) (req : Json) (k boxes : ℕ) :
    Except String (VerifyPolytopes 𝕋 k) := do
  -- the polytopes and their rows, one after the other
  let cases := (← natArrField req "cases").toList
  let counts ← match ← field req "K" with
    | .arr _ => natArrField req "K"
    | _ => pure (Array.replicate cases.length (← natField req "K"))
  let Ad ← parseMatDyn dops.readExact (← field req "A")
  if Ad.c ≠ k then throw s!"{op}: `A` has {Ad.c} columns, not the network's {k} outputs"
  let bv ← parseVecFixed dops.readExact Ad.r (← field req "b")
  if counts.size ≠ cases.length then throw s!"{op}: `K` needs a number per polytope of `cases`"
  if counts.contains 0 ∨ Ad.r ≠ counts.foldl (· + ·) 0 then
    throw s!"{op}: `A` needs `K` > 0 rows for each of the {cases.length} polytopes of `cases`"
  if cases.any (· ≥ boxes) then throw s!"{op}: a polytope of a case without a box"
  let offsets := counts.foldl (fun (acc, s) c => (acc.push s, s + c)) ((#[] : Array ℕ), 0) |>.1
  pure { P := cases.length, K := fun p => counts.getD p.val 0
         A := fun p r j => if h : offsets.getD p.val 0 + r.val < Ad.r ∧ j.val < Ad.c then
           Ad.M ⟨_, h.1⟩ ⟨j.val, h.2⟩ else FloatOps.zero
         b := fun p r => if h : offsets.getD p.val 0 + r.val < Ad.r then bv ⟨_, h⟩
           else FloatOps.zero
         pc := fun p => cases.getD p.val 0 }

/-- The rows of `Q` as `K` rows of each polytope, the missing ones zero. -/
private def aux_pad {k : ℕ} (Q : VerifyPolytopes 𝕋 k) (K : ℕ) :
    (Fin Q.P → Mat 𝕋 K k) × (Fin Q.P → Vec 𝕋 K) :=
  let entry (p : Fin Q.P) (r : Fin K) : Fin (Q.K p) ⊕ Unit :=
    if h : r.val < Q.K p then .inl ⟨r.val, h⟩ else .inr ()
  (fun p r j => match entry p r with
    | .inl i => Q.A p i j
    | .inr _ => FloatOps.zero,
   fun p r => match entry p r with
    | .inl i => Q.b p i
    | .inr _ => FloatOps.zero)

/-- The network, the boxes and the polytopes of a request: `K p` rows of polytope `p`. -/
private structure RowsProblem (𝕋 : Type) where
  n : ℕ
  layers : List (Float.ReluLayer 𝕋)
  lo : List (Vec 𝕋 n)
  hi : List (Vec 𝕋 n)
  P : ℕ
  K : Fin P → ℕ
  A : (p : Fin P) → Mat 𝕋 (K p) (Float.ReluLayer.outDim n layers)
  b : (p : Fin P) → Vec 𝕋 (K p)
  pc : Fin P → ℕ

/-- The property and the network of the request, checked. -/
private def aux_rowsProblem (dops : DtypeOps 𝕋) (op : String) (req : Json) :
    Except String (RowsProblem 𝕋) := do
  let ⟨n, lo, hi⟩ ← aux_boxes dops op req
  -- the chain
  let layers ← aux_network dops op n (← arrField req "layers").toList
  let ⟨P, K, A, b, pc⟩ ← aux_polytopes dops op req (Float.ReluLayer.outDim n layers) lo.length
  pure { n, layers, lo, hi, P, K, A, b, pc }

/-- The network, the boxes and the polytopes of a request, `K` rows of each polytope. -/
private structure VerifyProblem (𝕋 : Type) where
  n : ℕ
  layers : List (Float.ReluLayer 𝕋)
  lo : List (Vec 𝕋 n)
  hi : List (Vec 𝕋 n)
  K : ℕ
  P : ℕ
  A : Fin P → Mat 𝕋 K (Float.ReluLayer.outDim n layers)
  b : Fin P → Vec 𝕋 K
  pc : Fin P → ℕ

/-- The property and the network of the request for a run on polytopes of `K` rows each. -/
private def aux_problem (dops : DtypeOps 𝕋) (op : String) (req : Json) :
    Except String (VerifyProblem 𝕋) := do
  let K ← natField req "K"
  let Q ← aux_rowsProblem dops op req
  let (A, b) := aux_pad ⟨Q.P, Q.K, Q.A, Q.b, Q.pc⟩ K
  pure { n := Q.n, layers := Q.layers, lo := Q.lo, hi := Q.hi, K, P := Q.P, A, b, pc := Q.pc }

/-- The chain as a function of its input. -/
private def aux_function (n : ℕ) (layers : List (Float.ReluLayer 𝕋)) (x : Vec 𝕋 n) :
    Vec 𝕋 (Float.ReluLayer.outDim n layers) :=
  match aux_point layers ⟨n, Vector.ofFn x⟩ with
  | some ⟨d, y⟩ => if h : d = _ then fun i => (h ▸ y).get i else fun _ => FloatOps.zero
  | none => fun _ => FloatOps.zero

/-- A count of the request, or `dflt` if absent. -/
private def aux_nat (req : Json) (name : String) (dflt : ℕ) : Except String ℕ :=
  if (fieldOpt req name).isSome then natField req name else pure dflt

/-- A flag of the request, or `dflt` if absent. -/
private def aux_bool (req : Json) (name : String) (dflt : Bool) : Except String Bool :=
  match fieldOpt req name with
  | none => pure dflt
  | some (.bool v) => pure v
  | some _ => throw s!"verifyZonotack: `{name}` must be true or false"

/-- One of two names of the request: `true` for `yes`, `false` for `no` (or absent). -/
private def aux_choice (req : Json) (name yes no : String) : Except String Bool :=
  match fieldOpt req name with
  | none => pure false
  | some (.str s) =>
    if s = yes then pure true else if s = no then pure false
    else throw s!"verifyZonotack: `{name}` must be {yes} or {no}, not `{s}`"
  | some _ => throw s!"verifyZonotack: `{name}` must be a string"

/-- A scalar of the request. -/
private def aux_scalar (dops : DtypeOps 𝕋) (req : Json) (name : String) : Except String 𝕋 := do
  dops.readExact name (← scalarField req name)

/-- The options of the request (CORA.cpp's names). -/
private def aux_options (dops : DtypeOps 𝕋) (req : Json) :
    Except String (SetBasedNet.VerifyOptions 𝕋) := do
  pure {
    -- the queue and the falsification
    batch := ← aux_nat req "mini_batch_size" 1024
    maxIter := ← natField req "max_verif_iter"
    halfHalf := ← aux_choice req "verify_dequeue_type" "half-half" "front"
    append := ← aux_choice req "verify_enqueue_type" "append" "prepend"
    zonotack := !(← aux_choice req "bab_falsification_method" "center" "zonotack")
    attackFirst := ← aux_choice req "falsification_order" "attack-first" "bound-first"
    rootCheckFirst := ← aux_bool req "root_check_first" false
    maxCandidates := ← aux_nat req "max_candidates" 8
    -- the splits and the refinement
    pieces := ← aux_nat req "num_splits" 2
    dims := ← aux_nat req "num_dimensions" 1
    gradient := ← aux_choice req "input_split_heuristic" "zono-norm-gradient" "input-radius"
    refineIter := ← aux_nat req "refinement_max_iter" 8
    minMove := ← aux_scalar dops req "refinement_min_move"
    passes := ← aux_nat req "polytope_bound_approx_max_iter" 8
    rowSum := ← aux_choice req "fourier_motzkin_order" "cora" "coralean"
    margin := ← aux_scalar dops req "verified_margin"
    project := ← aux_bool req "project_stale_factors" true
    smoothing := ← aux_scalar dops req "frad_smoothing"
    offset := ← aux_scalar dops req "heuristic_gradient" }

/-- The first input dimensions of the request's limit `name` of generators, all if absent. -/
private def aux_gens (req : Json) (name : String) (n : ℕ) : Except String (List (Fin n)) := do
  pure ((List.finRange n).take (← aux_nat req name n))

/-- The error slots per ReLU layer (`num_approx_err`, all if absent): by the errors in the check, by
`approx_error_order` for the open sets, with the sensitivities where a layer has slots for some of
its neurons (`fewer`: whether some inputs have no generator). -/
private def aux_slots {n : ℕ} (req : Json) (layers : List (Float.ReluLayer 𝕋)) (fewer : Bool) :
    Except String (List (GraphSlots 𝕋) × (Vector 𝕋 n → List (GraphSlots 𝕋))) := do
  let relus := layers.filter (·.relu)
  let sens ← aux_choice req "approx_error_order" "sensitivity*length" "length"
  if (fieldOpt req "num_approx_err").isNone then return ([], fun _ => [])
  let m ← natField req "num_approx_err"
  -- CORA.cpp reads the sensitivities only where they order something
  let limited := fewer || relus.any fun L => m < L.m - aux_carried L
  let orders := sens && limited && relus.any fun L => 0 < m && m < L.m - aux_carried L
  pure (relus.map fun _ => .largest m #[], fun x => if orders then
    (Float.ReluLayer.slotWeights n layers x).map fun w => .largest m w
    else relus.map fun _ => .largest m #[])

/-- The lists of naturals that the request's `name` gives per batch and open box, `none` if absent:
input factors `[g]` and neurons `[l, i]`, these as entries (`aux_offsets`). -/
private def aux_choices (req : Json) (name : String) (offsets : Array ℕ) :
    Except String (Option (Array (Array (List (List ℕ))))) := do
  let some j := fieldOpt req name | return none
  let list (j : Json) := match j.getArr? with
    | .ok a => pure a
    | .error _ => throw s!"verifyZonotack: `{name}` must be a list per batch, open box and choice"
  let choices ← (← list j).mapM fun batch => do (← list batch).mapM fun box => do
    (← list box).toList.mapM fun choice => do
      let ks ← (← list choice).toList.mapM fun v => match v.getNat? with
        | .ok k => pure k
        | .error _ => throw s!"verifyZonotack: `{name}` holds natural numbers"
      pure (match ks with
        | [l, i] => [l, offsets.getD l 0 + i]
        | ks => ks)
  pure (some choices)

/-- A list of scalars of the request: a column vector, empty for none. -/
private def aux_list (dops : DtypeOps 𝕋) (req : Json) (name : String) : Except String (List 𝕋) := do
  let ⟨m, v⟩ ← parseVecDyn dops.readExact (← field req name)
  pure ((List.finRange m).map v)

/-- The options of the bounding `zonotope-alpha`; `none` for the zonotope alone (`conzonotope`
without `backward_bound`). The slopes' numbers are read only for a positive `alpha_iterations`. -/
private def aux_slopeOptions (dops : DtypeOps 𝕋) (req : Json) :
    Except String (Option (SetBasedNet.SlopeOptions 𝕋)) := do
  let alpha ← aux_choice req "bounding_method" "zonotope-alpha" "conzonotope"
  let backward ← aux_bool req "backward_bound" false
  if !alpha && !backward then return none
  let steps ← if alpha then aux_nat req "alpha_iterations" 10 else pure 0
  let on := 0 < steps
  let scalar (name : String) := if on then aux_scalar dops req name else pure FloatOps.zero
  let powers (name : String) := if on then aux_list dops req name else pure []
  let b1 ← powers "beta1_pow"
  let b2 ← powers "beta2_pow"
  if b1.length < steps ∨ b2.length < steps then
    throw s!"verifyZonotack: `beta1_pow` and `beta2_pow` need a power per step, {steps}"
  pure (some {
    backward, steps
    crown := ← aux_choice req "alpha_method" "crown" "zonotope"
    step := ← scalar "alpha_step_size"
    patience := ← aux_nat req "alpha_patience" 3
    beta1Pow := b1, beta2Pow := b2
    adamFloor := ← scalar "adam_floor" })

/-- A stored vector on the wire. -/
private def aux_vec (dops : DtypeOps 𝕋) {n : ℕ} (v : Vector 𝕋 n) : Json :=
  printVec dops.showExact fun j => v.get j

/-- The batches on the wire: objects of `sets`, per set `x`, `r`, `case` and its lower bounds
`lower`. -/
private def aux_batches (dops : DtypeOps 𝕋) (trace : Bool) {n : ℕ}
    (bs : List (List (Vector 𝕋 n × Vector 𝕋 n × ℕ × Array 𝕋 × List (Array 𝕋)))) : Json :=
  let column (v : Array 𝕋) := aux_vec dops (Vector.ofFn (n := v.size) fun i => v[i])
  Json.arr (bs.map fun batch => Json.mkObj [("sets",
    Json.arr (batch.map fun (x, r, c, lw, steps) => Json.mkObj <|
      [("x", aux_vec dops x), ("r", aux_vec dops r), ("case", Lean.toJson c),
        ("lower", column lw)] ++
      if trace then [("alpha_lower", Json.arr (steps.map column).toArray)] else []).toArray)]
    ).toArray


/-- The draws of the request: matrices of `n` columns, a row per sample. -/
private def aux_draws (dops : DtypeOps 𝕋) (n : ℕ) (req : Json) :
    Except String (List (Array (Vector 𝕋 n))) := do
  (← arrField req "draws").toList.mapM fun j => do
    let d ← parseMatDyn dops.readExact j
    if d.c ≠ n then throw s!"verifyPgd: a draw has {d.c} columns, not the input's {n}"
    pure (Array.ofFn fun i : Fin d.r => Vector.ofFn fun j : Fin n =>
      if h : j.val < d.c then d.M i ⟨j.val, h⟩ else FloatOps.zero)

/-- A list of vectors on the wire, a matrix of a row each. -/
private def aux_mat (dops : DtypeOps 𝕋) {n : ℕ} (xs : Array (Vector 𝕋 n)) : Json :=
  printMat dops.showExact (r := xs.size) (c := n) fun i j => (xs[i]).get j


/-- The layers `{W, b, activation}` of a chain with sigmoid or tanh, `n` inputs first. -/
private def aux_actNet (dops : DtypeOps 𝕋) (op : String) :
    (n : ℕ) → List Json → Except String (Σ k, ActNet 𝕋 n k)
  | n, [] => pure ⟨n, .nil⟩
  | n, layer :: rest => do
    checkFields "layer" layer ["W", "b", "activation", "k"]
    let ⟨m, W⟩ ← parseMatColsFixed dops.readExact n (← field layer "W")
    let b ← parseVecFixed dops.readExact m (← field layer "b")
    let act ← match ← strField layer "activation" with
      | "identity" => pure ActKind.identity
      | "relu" => pure ActKind.relu
      | "sigmoid" => pure (ActKind.sigmoid (← natField layer "k"))
      | "tanh" => pure (ActKind.tanh (← natField layer "k"))
      | a => throw s!"{op}: a layer's `activation` must be identity, relu, sigmoid or tanh, \
        not `{a}`"
    let ⟨k, tail⟩ ← aux_actNet dops op m rest
    pure ⟨k, .layer W b act tail⟩

/-- The sigmoid at a point as CORA.cpp evaluates it, `1 / (exp(-x) + 1)`. -/
private def aux_sigmoid (p : ℕ) (x : 𝕋) : 𝕋 :=
  FloatOps.divUp FloatOps.one (FloatOps.addUp (expUp p (FloatOps.neg x)) FloatOps.one)

/-- The chain at a point; `tanhUp`, at `nearest` the machine's `tanh` as CORA.cpp's. The point's
exponential takes 26 halvings whatever the lines' `k`: a shallow one would confirm no
counterexample. -/
private def aux_actPoint : {n k : ℕ} → ActNet 𝕋 n k → Vector 𝕋 n → Vector 𝕋 k
  | _, _, .nil, x => x
  | _, _, .layer W b act rest, x =>
    aux_actPoint rest <| Vector.ofFn fun i =>
      let z := FloatOps.addUp (dotUp (W i) fun j => x.get j) (b i)
      match act with
      | .identity => z
      | .relu => if FloatOps.ltStrict FloatOps.zero z then z else FloatOps.zero
      | .sigmoid _ => aux_sigmoid 26 z
      | .tanh _ => tanhUp 26 z

/-- Whether a layer of the request is a sigmoid or a tanh. -/
private def aux_smooth (layers : Array Json) : Bool :=
  layers.any fun l => match (fieldOpt l "activation").bind (·.getStr?.toOption) with
    | some a => a == "sigmoid" || a == "tanh"
    | none => false

/-- The boxes that the search starts from, `outer`, where one is not the property's: those
that also hold the ends rounded to binary32 (`SetBasedNet.outerBox`). -/
private def aux_outer (dops : DtypeOps 𝕋) {n : ℕ} (lo hi : List (Vec 𝕋 n)) : List (String × Json) :=
  let boxes := (List.zipWith (fun l u =>
    let B := SetBasedNet.outerBox (roundings32 dops).near l u
    (Vector.ofFn B.1, Vector.ofFn B.2)) lo hi).toArray
  let inside := (lo.zip hi).zipIdx.all fun ((l, u), c) => match boxes[c]? with
    | some B => (List.finRange n).all fun j =>
      FloatOps.le (l j) (B.1.get j) && FloatOps.le (B.2.get j) (u j)
    | none => true
  if inside then [] else [("outer", Json.mkObj
    [("lo", printMat dops.showExact (c := n) fun i : Fin boxes.size => (boxes[i]).1.get),
      ("hi", printMat dops.showExact (c := n) fun i : Fin boxes.size => (boxes[i]).2.get)])]

/-- The reply of a run of `verifyZonotack`. -/
private def aux_verifyReply (dops : DtypeOps 𝕋) (trace : Bool) {n k : ℕ} (lo hi : List (Vec 𝕋 n))
    (run : SetBasedNet.VerifyRun 𝕋 n k) (reluRows : ℕ) : List (String × Json) :=
  let status := if run.falsified.isSome then "sat" else if run.verified then "unsat" else "unknown"
  let found : List (String × Json) := match run.falsified with
    | some (x, y) => [("x", printVec dops.showExact x), ("y", printVec dops.showExact y)]
    | none => []
  [("status", Json.str status)] ++ aux_outer dops lo hi ++ found ++
    [("batches", aux_batches dops trace run.batches), ("iterations", Lean.toJson run.iterations),
      ("boxes", Lean.toJson run.boxes), ("check_verified", Lean.toJson run.checkVerified),
      ("empty_children", Lean.toJson run.emptyChildren),
      ("point_children", Lean.toJson run.pointChildren),
      ("refined_children", Lean.toJson run.refinedChildren),
      ("queue_peak", Lean.toJson run.queuePeak), ("relu_rows", Lean.toJson reluRows)]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `neuralNetwork.verifyZonotack` on a chain with sigmoid or tanh: `Float.SetBasedNet.verify` with
`ActNet.enclosures`, and with `backward_bound` or `zonotope-alpha` `ActNet.crownBounding`. Every
input and every neuron's error has a generator; the splits are of the input only. -/
@[noinline, nospecialize]
def verifyActNetOp (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  let op := "verifyZonotack"
  checkFields op req ["layers", "lo", "hi", "A", "b", "K", "cases", "mini_batch_size",
    "max_verif_iter", "verify_dequeue_type", "verify_enqueue_type", "bab_falsification_method",
    "falsification_order", "root_check_first", "max_candidates", "num_splits", "num_dimensions",
    "input_split_heuristic", "refinement_max_iter", "refinement_min_move",
    "polytope_bound_approx_max_iter", "verified_margin", "project_stale_factors", "frad_smoothing",
    "heuristic_gradient", "bounding_method", "poly_method", "backward_bound", "alpha_method",
    "alpha_iterations", "alpha_step_size", "alpha_patience", "beta1_pow", "beta2_pow", "adam_floor",
    "trace"]
  -- the lines by the secant only
  if ← aux_choice req "poly_method" "singh" "bounds" then
    throw s!"{op}: sigmoid and tanh are served with the `poly_method` bounds only"
  -- the problem and the options
  let ⟨n, lo, hi⟩ ← aux_boxes dops op req
  let ⟨k, net⟩ ← aux_actNet dops op n (← arrField req "layers").toList
  let Kr ← natField req "K"
  let Q ← aux_polytopes dops op req k lo.length
  let (A, b) := aux_pad Q Kr
  let pc := Q.pc
  let trace ← aux_bool req "trace" false
  let o ← aux_options dops req
  step_requireProvedVerify dops s!"neuralNetwork.{op}" o.margin
  -- the bounding of the check: the zonotope alone, or CROWN's bound and the ReLUs' slopes
  let slopes ← aux_slopeOptions dops req
  if slopes.any (fun so => 0 < so.steps && !so.crown) then
    throw s!"{op}: sigmoid and tanh are served with the `alpha_method` crown only"
  let Φ : Vec 𝕋 n → Vec 𝕋 k := fun x => (aux_actPoint net (Vector.ofFn x)).get
  let bounding : SetBasedNet.Bounding 𝕋 n := match slopes with
    | none => SetBasedNet.zonotopeBounding Kr o.margin pc
    | some so => net.crownBounding (List.finRange n) A b pc o.margin so
  let run := SetBasedNet.verify (net.enclosures (List.finRange n) (SetBasedNet.scoreSplits o))
    bounding Φ (roundings32 dops) lo hi A b pc o
  pure (aux_verifyReply dops trace lo hi run 0)

/-- `neuralNetwork.verifyZonotack`: `Float.SetBasedNet.verify` on the chain and the property of
the request; `status` (`sat`, `unsat`, `unknown`), `x`, `y` for `sat`, `batches` (with `trace`, per
set the rows' bounds of the steps on the slopes), the counts. -/
@[noinline, nospecialize]
def verifyZonotackOp (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  let op := "verifyZonotack"
  if aux_smooth (← arrField req "layers") then return ← verifyActNetOp dops req
  checkFields op req ["layers", "lo", "hi", "A", "b", "K", "cases", "mini_batch_size",
    "max_verif_iter", "verify_dequeue_type", "verify_enqueue_type", "bab_falsification_method",
    "falsification_order", "root_check_first", "max_candidates", "num_splits", "num_dimensions",
    "input_split_heuristic", "refinement_max_iter", "refinement_min_move",
    "polytope_bound_approx_max_iter", "verified_margin", "project_stale_factors", "frad_smoothing",
    "heuristic_gradient", "num_relu_constraints", "relu_constraints_all", "bounding_method",
    "backward_bound", "alpha_method", "alpha_iterations", "alpha_step_size", "alpha_patience",
    "beta1_pow", "beta2_pow", "adam_floor", "num_init_gens", "num_approx_err", "approx_error_order",
    "fourier_motzkin_order", "split_choices", "relu_row_choices", "remember_point_splits_only",
    "trace"]
  let ⟨n, layers, lo, hi, Kr, _, A, b, pc⟩ ← aux_problem dops op req
  let trace ← aux_bool req "trace" false
  let o ← aux_options dops req
  step_requireProvedVerify dops s!"neuralNetwork.{op}" o.margin
  -- the network's enclosures and function
  let gens ← aux_gens req "num_init_gens" n
  let (slots, openSlots) ← aux_slots req layers (gens.length < n)
  let openGens : Vector 𝕋 n → Vector 𝕋 n → List (Fin n) :=
    if gens.length < n && o.gradient then
      Float.ReluLayer.inputGenerators n layers gens.length o.smoothing o.offset else fun _ _ => gens
  if gens.length < n && !o.gradient then
    throw s!"{op}: a limited `num_init_gens` needs the `input_split_heuristic` zono-norm-gradient"
  -- the splits, a score's or the caller's, and the neurons with ReLU rows
  let listed ← aux_choices req "split_choices" (aux_offsets layers)
  if listed.any fun l => 2 < o.pieces && l.any (·.any (·.any (·.length == 2))) then
    throw s!"{op}: a split neuron needs `num_splits` 2"
  -- which split neurons the children remember: none if absent
  let pointOnly : Option Bool ← match fieldOpt req "remember_point_splits_only" with
    | none => pure none
    | some _ => some <$> aux_bool req "remember_point_splits_only" true
  let splits : SetBasedNet.SplitChoice 𝕋 n (Float.ReluLayer.outDim n layers) := match listed with
    | some l => Float.ReluLayer.listedSplits layers openSlots o.pieces pointOnly l
    | none => SetBasedNet.scoreSplits o
  let rowChoices ← aux_choices req "relu_row_choices" (aux_offsets layers)
  let openNeurons : ℕ → ℕ → Vector 𝕋 n → Zonotope (Vec 𝕋 n) → List (ℕ × ℕ) := fun i j _ _ =>
    (((rowChoices.getD #[]).getD i #[]).getD j []).filterMap fun
      | [l, k] => some (l, k)
      | _ => none
  let enclose :=
    Float.ReluLayer.enclosures n layers gens slots openGens openSlots openNeurons splits
  let Φ := aux_function n layers
  let round32 := roundings32 dops
  -- the bounding of the check: the zonotope alone, or CROWN's bound and the slopes
  let slopes ← aux_slopeOptions dops req
  if slopes.any (fun so => 0 < so.steps && !so.crown) && (gens.length < n || !slots.isEmpty) then
    throw s!"{op}: the `alpha_method` zonotope needs every generator (its gradient reads them)"
  let bounding := match slopes with
    | none => SetBasedNet.dropEmpty n layers gens slots
        (SetBasedNet.zonotopeBounding Kr o.margin pc)
    | some so => SetBasedNet.crownBounding n layers gens slots A b pc o.margin so
  let run := SetBasedNet.verify enclose bounding Φ round32 lo hi A b pc o
  -- CORA's ReLU rows (all ReLU neurons for inf), built for the listed neurons
  let reluAll ← aux_bool req "relu_constraints_all" false
  let reluCount ← aux_nat req "num_relu_constraints" 0
  let reluRows := if reluAll then
    (layers.filter (·.relu)).foldr (fun L acc => L.m - aux_carried L + acc) 0 else reluCount
  if reluRows > 0 ∧ run.refinedChildren > 0 ∧ rowChoices.isNone then
    throw s!"{op}: the run refines with {reluRows} ReLU rows, but `relu_row_choices` is missing"
  pure (aux_verifyReply dops trace lo hi run reluRows)

/-- The options of the search on the affine forms, none without `affine_bab`. -/
private def aux_affineOptions (dops : DtypeOps 𝕋) (req : Json) :
    Except String (Option (AffineOptions 𝕋)) := do
  if !(← aux_bool req "affine_bab" false) then return none
  pure (some {
    chord := ← aux_choice req "affine_bab_slopes" "chord" "crown"
    -- the steps on a node's multipliers, and the bisections of the splits' order, CORA.cpp's 30
    polyak := ← aux_nat req "affine_bab_polyak" 2, target := ← aux_scalar dops req "affine_target"
    bisections := 30
    eps := ← aux_scalar dops req "machine_eps"
    emptySide := ← aux_scalar dops req "empty_side", tiny := ← aux_scalar dops req "tiny"
    -- the search, a batch at least two nodes as CORA.cpp's
    batch := max 2 (← aux_nat req "affine_bab_batch" 16384)
    frontierBytes := ← natField req "frontier_bytes", batches := ← natField req "batches" })

/-- The guides of the request (CORA.cpp's steps in float32 and look-ahead): objects of a `case`, a
`polytope` (none: all open rows' roots), `nodes` and `next`, as the oracle's README lists them. -/
private def aux_guides (dops : DtypeOps 𝕋) (req : Json) (offsets : Array ℕ) :
    Except String (CrownBab.Guides 𝕋) := do
  if (fieldOpt req "guides").isNone then return {}
  let vec (j : Json) : Except String (Array 𝕋) := do
    let ⟨_, v⟩ ← parseVecDyn dops.readExact j
    pure (Array.ofFn v)
  -- the numbers of a ReLU layer's neurons, zero at the entries before them
  let vecs (j : Json) (name : String) : Except String (List (Array 𝕋)) := do
    (← arrField j name).toList.zipIdx.mapM fun (v, l) => do
      pure (Array.replicate (offsets.getD l 0) FloatOps.zero ++ (← vec v))
  -- the guides by case and polytope
  let mut roots : List (ℕ × CrownBab.Guide 𝕋) := []
  let mut search : List ((ℕ × ℕ) × CrownBab.Guide 𝕋) := []
  let mut affine : List ((ℕ × ℕ) × AffineGuide 𝕋) := []
  let mut next : List ((ℕ × ℕ) × CrownBab.Branching) := []
  for g in ← arrField req "guides" do
    let c ← natField g "case"
    let nodes ← if (fieldOpt g "nodes").isSome then arrField g "nodes" else pure #[]
    if (fieldOpt g "next").isSome then
      -- the neurons split next, a pair of a ReLU layer and a neuron, or none
      let picks ← (← arrField g "next").mapM fun j => match fromJson? (α := Array ℕ) j with
        | .ok #[l, i] => pure (some (l, offsets.getD l 0 + i))
        | .ok #[] => pure none
        | _ => throw "verifyCrownBab: `next` holds pairs of a ReLU layer and a neuron, or none"
      next := ((c, ← natField g "polytope"), fun m => picks.getD m none) :: next
    if nodes.isEmpty then continue
    -- the multipliers on the affine forms, or the slopes and multipliers of CROWN's bound
    if ← aux_bool g "affine" false then
      let entries ← nodes.mapM fun j => do
        pure (← aux_bool j "evaluated" false, (← vec (← field j "p")).zip (← vec (← field j "q")))
      affine := ((c, ← natField g "polytope"), fun m => entries.getD m (false, #[])) :: affine
    else
      let entries ← nodes.mapM fun node => do
        let rows ← match node.getArr? with
          | .ok a => pure a
          | .error _ => throw "verifyCrownBab: a node of `guides` must be a list of rows"
        rows.mapM fun j => do pure (← vecs j "alpha", ← vecs j "beta")
      let guide : CrownBab.Guide 𝕋 := fun m i => (entries.getD m #[]).getD i ([], [])
      match fieldOpt g "polytope" with
      | none => roots := (c, guide) :: roots
      | some _ => search := ((c, ← natField g "polytope"), guide) :: search
  let (r, s, a, b) := (roots, search, affine, next)
  pure { roots := fun c => r.lookup c, search := fun c p => s.lookup (c, p)
         affine := fun c p => a.lookup (c, p), branching := fun c p => b.lookup (c, p) }

/-- A list of scalars on the wire, a column. -/
private def aux_column (dops : DtypeOps 𝕋) (xs : List 𝕋) : Json :=
  let v := xs.toArray
  printVec dops.showExact (n := v.size) fun i => v[i]

/-- Rows of `K` scalars on the wire, a matrix of a row each. -/
private def aux_nodeRows (dops : DtypeOps 𝕋) (K : ℕ) (xs : List (List 𝕋)) : Json :=
  let v := (xs.map List.toArray).toArray
  printMat dops.showExact (r := v.size) (c := K) fun i j => (v[i]).getD j.val FloatOps.zero

/-- The bounds of the layers' inputs on the wire, per ReLU layer `l` and `u`, without the entries
that the layer carries on (`offsets`). -/
private def aux_layerBounds (dops : DtypeOps 𝕋) (offsets : Array ℕ)
    (layers : List (Array 𝕋 × Array 𝕋)) : Json :=
  Json.arr (layers.zipIdx.map fun ((l, u), k) => Json.mkObj
    [("l", aux_column dops (l.toList.drop (offsets.getD k 0))),
      ("u", aux_column dops (u.toList.drop (offsets.getD k 0)))]).toArray

/-- The bounds of a box of `verifyCrownBab` on the wire, `K p` rows of polytope `p`. -/
private def aux_crownBox (dops : DtypeOps 𝕋) (offsets : Array ℕ) (K : ℕ → ℕ) (B : CrownBab.Box 𝕋) :
    Json :=
  -- a search: the affine forms' values and CROWN's bounds
  let search (s : CrownBab.Search 𝕋) : Json := Json.mkObj <|
    [("polytope", Lean.toJson s.polytope)] ++
    (match s.affine with
      | some (root, nodes) => [("affine", Json.mkObj
          [("root", Json.str (dops.showExact root)),
            ("nodes", Json.arr (nodes.map fun v => Json.mkObj [("empty", Json.bool v.empty),
              ("values", Json.arr (v.values.map fun a => Json.str (dops.showExact a)).toArray)]
              ).toArray)])]
      | none => []) ++
    (match s.crown with
      | some (root, nodes) => [("crown", Json.mkObj
          [("root", aux_column dops root), ("nodes", aux_nodeRows dops (K s.polytope) nodes)])]
      | none => [])
  -- the box: its layers' bounds, the joint root and the searches
  Json.mkObj <| [("case", Lean.toJson B.case),
      ("record_bounds", aux_layerBounds dops offsets B.record),
      ("layer_bounds", aux_layerBounds dops offsets B.layers),
      ("enclosed_bounds", aux_layerBounds dops offsets (B.enclosed ()))] ++
    (match B.roots with
      | some (polytopes, bounds) => [("roots", Json.mkObj
          [("polytopes", Lean.toJson polytopes), ("bounds", aux_column dops bounds)])]
      | none => []) ++
    [("searches", Json.arr (B.searches.map search).toArray)]

/-- `neuralNetwork.verifyCrownBab`: `Float.SetBasedNet.verifyCrownBab` on the chain and the property
of the request; `status`, `x`, `y` for `sat`, what CORA.cpp counts and, with `trace`, the bounds
that the run takes, box by box. -/
@[noinline, nospecialize]
def verifyCrownBabOp (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  let op := "verifyCrownBab"
  checkFields op req ["layers", "lo", "hi", "A", "b", "K", "cases", "verified_margin",
    "crown_bab_steps", "crown_bab_root_steps", "crown_bab_alpha_step", "crown_bab_beta_step",
    "crown_bab_batch", "crown_bab_witnesses", "relu_bab_init_gens", "relu_bab_crown_rounds",
    "relu_bab_crown_iterations",
    "relu_bab_crown_step", "relu_bab_crown_windows", "max_candidates",
    "frontier", "batches", "beta1_pow", "beta2_pow",
    "adam_floor", "affine_bab", "affine_bab_slopes", "affine_bab_polyak", "affine_bab_batch",
    "affine_target", "frontier_bytes", "machine_eps", "empty_side", "tiny", "guides", "trace"]
  let ⟨n, layers, lo, hi, P, Kr, A, b, pc⟩ ← aux_rowsProblem dops op req
  let trace ← aux_bool req "trace" false
  -- a pass on a neuron's window leaves out exact zeros: its bound is that of the whole pass here
  let windows ← aux_bool req "relu_bab_crown_windows" false
  -- the options: CROWN's bounds of the layers' inputs, and the search
  let rounds ← aux_nat req "relu_bab_crown_rounds" 1
  if 1 < rounds then throw s!"{op}: `relu_bab_crown_rounds` must be 0 or 1"
  let o : CrownBab.VerifyOptions 𝕋 := {
    bounds := rounds = 1
    boundSteps := ← aux_nat req "relu_bab_crown_iterations" 20
    boundStep := ← aux_scalar dops req "relu_bab_crown_step"
    windows
    -- the ascents of a node and of the root
    steps := ← aux_nat req "crown_bab_steps" 20
    rootSteps := ← aux_nat req "crown_bab_root_steps" 100
    alphaStep := ← aux_scalar dops req "crown_bab_alpha_step"
    betaStep := ← aux_scalar dops req "crown_bab_beta_step"
    beta1Pow := ← aux_list dops req "beta1_pow", beta2Pow := ← aux_list dops req "beta2_pow"
    adamFloor := ← aux_scalar dops req "adam_floor"
    -- the search
    margin := ← aux_scalar dops req "verified_margin"
    batch := ← aux_nat req "crown_bab_batch" 1024
    witnesses := ← aux_nat req "crown_bab_witnesses" 16
    maxCandidates := ← aux_nat req "max_candidates" 8
    frontier := ← natField req "frontier", batches := ← natField req "batches"
    affine := ← aux_affineOptions dops req }
  let most := max o.boundSteps (max o.steps o.rootSteps)
  if o.beta1Pow.length < most ∨ o.beta2Pow.length < most then
    throw s!"{op}: `beta1_pow` and `beta2_pow` need a power per step, {most}"
  step_requireProvedVerify dops s!"neuralNetwork.{op}" o.margin
  let gens ← aux_gens req "relu_bab_init_gens" n
  let (verdict, counts) := SetBasedNet.verifyCrownBab n layers gens (aux_function n layers)
    (roundings32 dops) lo hi A b pc o
    (← aux_guides dops req (aux_offsets layers))
  let rowsOf (p : ℕ) : ℕ := if h : p < P then Kr ⟨p, h⟩ else 0
  -- the verdict and the counts
  let found : List (String × Json) := match verdict with
    | .verified => [("status", Json.str "unsat")]
    | .falsified (x, y) => [("status", Json.str "sat"), ("x", printVec dops.showExact x),
        ("y", printVec dops.showExact y)]
    | .unknown => [("status", Json.str "unknown")]
  pure (found ++ aux_outer dops lo hi ++ [("open_polytopes", Lean.toJson counts.opened),
    ("nodes", Lean.toJson counts.nodes),
    ("verified_nodes", Lean.toJson counts.verified)] ++
    (if o.affine.isSome then [("affine_verified", Lean.toJson counts.affineVerified),
      ("affine_nodes", Lean.toJson counts.affineNodes)] else []) ++ (match counts.root with
      | some m => [("root_margin", Json.str (dops.showExact m))]
      | none => []) ++
    (if trace then
      [("boxes",
        Json.arr (counts.boxes.map (aux_crownBox dops (aux_offsets layers) rowsOf)).toArray)]
    else []))

/-- The guides of the request (CORA.cpp's steps in float32): objects of a `case`, a `polytope`, the
`order` of the splits, the `slopes` of their chords and `nodes`, as the oracle's README lists
them. -/
private def aux_reluGuides (dops : DtypeOps 𝕋) (req : Json) (offsets : Array ℕ) :
    Except String (ℕ → ℕ → ReluBab.Guide 𝕋) := do
  let op := "verifyReluBab"
  let vec (j : Json) : Except String (Array 𝕋) := do
    let ⟨_, v⟩ ← parseVecDyn dops.readExact j
    pure (Array.ofFn v)
  -- one guide per case and polytope
  let mut guides : List ((ℕ × ℕ) × ReluBab.Guide 𝕋) := []
  if (fieldOpt req "guides").isSome then
    for g in ← arrField req "guides" do
      -- a neuron comes after the entries that its layer carries
      let picks ← (← arrField g "order").mapM fun j => match fromJson? (α := Array ℕ) j with
        | .ok #[l, i] => pure (l, offsets.getD l 0 + i)
        | _ => throw s!"{op}: `order` holds pairs of a ReLU layer and a neuron"
      let slopes ← vec (← field g "slopes")
      if slopes.size ≠ picks.size then throw s!"{op}: `slopes` needs a slope per pair of `order`"
      -- a node: the sides of its splits, and per row three multipliers per neuron
      let mut nodes : Std.HashMap (List Bool) (Array (Array 𝕋)) := {}
      for N in ← arrField g "nodes" do
        let path ← (← arrField N "path").toList.mapM fun j => match j with
          | .bool s => pure s
          | _ => throw s!"{op}: `path` holds a side per split, true: at least zero"
        nodes := nodes.insert path (← (← arrField N "rows").mapM vec)
      let table := nodes
      let entry (v : Array 𝕋) (i : ℕ) : 𝕋 := v.getD i FloatOps.zero
      let guide : ReluBab.Guide 𝕋 := {
        order := List.zipWith (fun (l, i) s => (l, i, s)) picks.toList slopes.toList
        node := fun path => (table.get? path).map fun rows i j =>
          let v := rows.getD i #[]
          (entry v (3 * j), entry v (3 * j + 1), entry v (3 * j + 2)) }
      guides := ((← natField g "case", ← natField g "polytope"), guide) :: guides
  let found := guides
  -- without a guide the polytope stays open
  pure fun c p => (found.lookup (c, p)).getD ⟨[], fun _ => none⟩

/-- The bounds of a box of `verifyReluBab` on the wire. -/
private def aux_reluBox (dops : DtypeOps 𝕋) (offsets : Array ℕ) (B : ReluBab.Box 𝕋) : Json :=
  Json.mkObj [("case", Lean.toJson B.case),
    ("record_bounds", aux_layerBounds dops offsets B.record),
    ("layer_bounds", aux_layerBounds dops offsets B.layers),
    ("enclosed_bounds", aux_layerBounds dops offsets B.enclosed),
    ("searches", Json.arr (B.searches.map fun (p, nodes) =>
      Json.mkObj [("polytope", Lean.toJson p), ("nodes", Lean.toJson nodes)]).toArray)]

/-- `neuralNetwork.verifyReluBab`: `Float.SetBasedNet.verifyReluBab` on the chain, the property and
the guides of the request; `status`, the counts, every node's best bound and, with `trace`, the
bounds of the layers' inputs and the searches box by box. -/
@[noinline, nospecialize]
def verifyReluBabOp (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  let op := "verifyReluBab"
  checkFields op req ["layers", "lo", "hi", "A", "b", "K", "cases", "verified_margin",
    "backward_bound", "relu_bab_faces", "relu_bab_init_gens", "relu_bab_crown_rounds",
    "relu_bab_crown_iterations", "relu_bab_crown_step", "relu_bab_crown_windows",
    "beta1_pow", "beta2_pow", "adam_floor", "guides", "trace"]
  let ⟨n, layers, lo, hi, _, _, A, b, pc⟩ ← aux_rowsProblem dops op req
  let trace ← aux_bool req "trace" false
  -- a pass on a neuron's window leaves out exact zeros, as at `verifyCrownBab`
  let windows ← aux_bool req "relu_bab_crown_windows" false
  -- the options: CROWN's bounds of the layers' inputs and of the rows, and the search
  let rounds ← aux_nat req "relu_bab_crown_rounds" 1
  if 1 < rounds then throw s!"{op}: `relu_bab_crown_rounds` must be 0 or 1"
  let o : ReluBab.Options 𝕋 := {
    bounds := rounds = 1
    boundSteps := ← aux_nat req "relu_bab_crown_iterations" 20
    boundStep := ← aux_scalar dops req "relu_bab_crown_step"
    windows
    beta1Pow := ← aux_list dops req "beta1_pow", beta2Pow := ← aux_list dops req "beta2_pow"
    adamFloor := ← aux_scalar dops req "adam_floor"
    backward := ← aux_bool req "backward_bound" false
    margin := ← aux_scalar dops req "verified_margin"
    faces := ← aux_nat req "relu_bab_faces" 64 }
  if o.beta1Pow.length < o.boundSteps ∨ o.beta2Pow.length < o.boundSteps then
    throw s!"{op}: `beta1_pow` and `beta2_pow` need a power per step, {o.boundSteps}"
  step_requireProvedVerify dops s!"neuralNetwork.{op}" o.margin
  let gens ← aux_gens req "relu_bab_init_gens" n
  let (verified, counts) := SetBasedNet.verifyReluBab n layers gens (roundings32 dops) lo hi A b pc
    o (← aux_reluGuides dops req (aux_offsets layers))
  -- the verdict, the counts and the bounds
  let bounds := counts.bounds.toArray
  pure ([("status", Json.str (if verified then "unsat" else "unknown"))] ++
    aux_outer dops lo hi ++ [("open_polytopes", Lean.toJson counts.opened),
    ("nodes", Lean.toJson counts.nodes), ("verified_nodes", Lean.toJson counts.verified),
    ("bounds", printVec dops.showExact (n := bounds.size) fun i => bounds[i])] ++
    (if trace then
      [("boxes",
        Json.arr (counts.boxes.map (aux_reluBox dops (aux_offsets layers))).toArray)]
    else []))

/-- `neuralNetwork.verifyHeuristic`: the scores of the heuristic `name` on the bounds `l`, `u`, the
errors `er`, the sensitivities `sens` and the gradients `grad` (absent: zero), with the ids split
before (`splits`, signed) from `first_id`; `score`, `candidate` (`computeHeuristic_candidate`). -/
def verifyHeuristicOp (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  let op := "verifyHeuristic"
  checkFields op req ["name", "l", "u", "er", "sens", "grad", "offset", "splits", "first_id",
    "only_unstable"]
  let ⟨n, l⟩ ← parseVecDyn dops.readExact (← field req "l")
  let u ← parseVecFixed dops.readExact n (← field req "u")
  let opt (name : String) : Except String (Vec 𝕋 n) :=
    match fieldOpt req name with
    | some j => parseVecFixed dops.readExact n j
    | none => pure fun _ => FloatOps.zero
  let splits ← (← arrField req "splits").toList.mapM fun j => match j.getInt? with
    | .ok v => pure v
    | .error _ => throw s!"{op}: `splits` holds integers"
  let score := SetBasedNet.computeHeuristic (← strField req "name") l u (← opt "er") (← opt "sens")
    (← opt "grad") (← aux_scalar dops req "offset") splits (← aux_nat req "first_id" 0)
    (← aux_bool req "only_unstable" false)
  pure [("score", printVec dops.showExact fun i => (score i).getD FloatOps.zero),
    ("candidate", Json.arr ((List.finRange n).map fun i => Json.bool (score i).isSome).toArray)]

/-- `neuralNetwork.verifyPgd`: `Float.SetBasedNet.verifyPgd` on the chain, the property, the
options and the draws of the request; `x`, `y` if found, the counts, the descents and the draws
taken. -/
def verifyPgdOp (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  let op := "verifyPgd"
  dops.requireUnguaranteed s!"neuralNetwork.{op}"
  checkFields op req ["layers", "lo", "hi", "A", "b", "K", "cases", "method", "steps", "restarts",
    "targeted", "sizes", "decay", "decay_at", "step_decay", "momentum", "hops", "hop_steps",
    "hop_keep", "hop_jumps", "polish_steps", "polish_step", "polish_keep", "polish_every",
    "max_candidates", "attack_batch", "rounds", "adam_floor", "polish_gate", "beta1_pow",
    "beta2_pow", "draws"]
  let ⟨n, layers, lo, hi, _, _, A, b, pc⟩ ← aux_problem dops op req
  -- the network: its function (the confirm check's), and its layers as rows for the gradient
  let Φ := aux_function n layers
  let round32 := roundings32 dops
  if layers.any fun L => 0 < aux_carried L then
    throw s!"{op}: the gradient is of a chain of layers, without `source` or `residuals`"
  let rows := layers.map fun L =>
    (Array.ofFn fun i : Fin L.m => Array.ofFn fun j : Fin L.c => L.W i j,
      Array.ofFn fun i : Fin L.m => L.b i, L.relu)
  -- the options and the draws
  let method ← strField req "method"
  if method ≠ "pgd" ∧ method ≠ "center" then
    throw s!"{op}: `method` must be pgd or center, not `{method}`"
  let o : SetBasedNet.PgdOptions 𝕋 := {
    -- the attack, the steps and the restarts
    center := method == "center"
    steps := ← natField req "steps", restarts := ← natField req "restarts"
    targeted := ← aux_bool req "targeted" false, sizes := ← aux_list dops req "sizes"
    decay := ← aux_scalar dops req "decay", decayAt := ← aux_list dops req "decay_at"
    stepDecay := ← aux_scalar dops req "step_decay", momentum := ← aux_scalar dops req "momentum"
    -- the hops, the polish and the deterministic mode's inputs
    hops := ← natField req "hops", hopSteps := ← natField req "hop_steps"
    hopKeep := ← natField req "hop_keep", hopJumps := ← aux_list dops req "hop_jumps"
    polishSteps := ← natField req "polish_steps", polishStep := ← aux_scalar dops req "polish_step"
    polishKeep := ← natField req "polish_keep", polishEvery := ← natField req "polish_every"
    maxCandidates := ← natField req "max_candidates", attackBatch := ← natField req "attack_batch"
    rounds := ← natField req "rounds", adamFloor := ← aux_scalar dops req "adam_floor"
    polishGate := ← aux_scalar dops req "polish_gate"
    beta1Pow := ← aux_list dops req "beta1_pow", beta2Pow := ← aux_list dops req "beta2_pow" }
  -- the run
  let run := SetBasedNet.verifyPgd rows Φ round32 lo hi A b pc o (← aux_draws dops n req)
  let found : List (String × Json) := match run.found with
    | some (x, y) => [("x", printVec dops.showExact x), ("y", printVec dops.showExact y)]
    | none => []
  let descents := run.descents.map fun (x, bx, bl) => Json.mkObj [("x", aux_mat dops x),
    ("best_x", aux_mat dops bx),
    ("best_loss", printVec dops.showExact (n := bl.size) fun i => (bl[i]).getD FloatOps.zero),
    ("best_set", Json.arr (bl.map fun v => Json.bool v.isSome))]
  -- the result, the counts, the descents and the draws taken
  pure ([("found", Json.bool run.found.isSome)] ++ found ++
    [("iterations", Lean.toJson run.iterations),
    ("evaluations", Lean.toJson run.evaluations), ("candidates", Lean.toJson run.candidates),
    ("descents", Json.arr descents.toArray), ("drawn", Lean.toJson run.drawn)])

/-- `neuralNetwork.slopeGradient`: the zonotope `Z` of the box `x`, `r` at the `slopes`, and the
gradient in them at the derivatives `gc`, `gG` in `Z` (`Float.ReluLayer.slopeGradient`, CORA.cpp's
`priv_alpha_gradients`), or with `box` its brackets (`ReluChain.slopeGradientFloat`). -/
@[noinline, nospecialize]
def slopeGradientOp (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  let op := "slopeGradient"
  checkFields op req ["layers", "x", "r", "slopes", "gc", "gG", "box"]
  let ⟨n, x⟩ ← parseVecDyn dops.readExact (← field req "x")
  let r ← parseVecFixed dops.readExact n (← field req "r")
  let layers ← aux_network dops op n (← arrField req "layers").toList
  let offsets := aux_offsets layers
  -- the slopes, after the entries that a layer carries
  let given ← (← arrField req "slopes").toList.mapM fun j => do
    let ⟨_, v⟩ ← parseVecDyn dops.readExact j
    pure (Array.ofFn v)
  if given.length ≠ offsets.size then
    throw s!"{op}: `slopes` needs a column for each of the {offsets.size} ReLU layers"
  let α := given.zipIdx.map fun (v, k) =>
    Array.replicate (offsets.getD k 0) FloatOps.zero ++ v
  -- the output's zonotope at them, and the derivatives in its center and generators
  let Z := Zonotope.ofRadii (List.finRange n) (Vector.ofFn x) (Vector.ofFn r)
  let Y := (Float.ReluLayer.encloseChain n layers [] α Z).materialise
  let gc ← parseVecFixed dops.readExact (Float.ReluLayer.outDim n layers) (← field req "gc")
  let G ← parseMatDyn dops.readExact (← field req "gG")
  if G.r ≠ Float.ReluLayer.outDim n layers ∨ G.c ≠ Y.h then
    throw s!"{op}: `gG` needs a row per output and a column for each of the {Y.h} generators"
  -- the brackets on request
  let out (g : List Json) :=
    [("Z", printZonotope dops.showExact Y), ("gradient", Json.arr g.toArray)]
  if ← boolFieldOr req "box" false then
    let ⟨k, r⟩ := ReluChain.ofReluLayers n layers
    let gc ← parseVecFixed dops.readExact k (← field req "gc")
    let rows := Array.ofFn fun j => Array.ofFn fun i => G.M i j
    let g := r.slopeGradientFloat α Z.c Z.G gc fun j i => (rows.getD j #[]).getD i FloatOps.zero
    return out (g.zipIdx.map fun (v, k) =>
      let own : Array (Bracket 𝕋) := v.extract (offsets.getD k 0) v.size
      printIntervalVec dops.showExact (n := own.size) ⟨fun i => own[i].lo, fun i => own[i].hi⟩)
  let g := Float.ReluLayer.slopeGradient n layers α Z (Array.ofFn gc)
    (Array.ofFn fun j => Array.ofFn fun i => G.M i j)
  pure (out (g.zipIdx.map fun (v, k) => aux_column dops (v.toList.drop (offsets.getD k 0))))

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
