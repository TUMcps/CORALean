import CORALean.NN.Operations.VerifyFloat
import CORALean.NN.Operations.VerifyHeuristicFloat
import CORALean.NN.Operations.VerifyPgdFloat
import CORALean.NN.Operations.EvaluateGraph
import CORALean.NN.Layers.Operations.ReluRelaxation
import CORALean.NN.Layers.Operations.ReluSlope
import CORALean.Examples.Oracle.Ops.OpCommon
import CORALean.Examples.Oracle.Codec

/-!
# The set-based verification of a ReLU chain: CORA.cpp's verify at round-to-nearest

`neuralNetwork.verifyZonotack` runs `Float.SetBasedNet.verify` on a chain of CORA.cpp's layers
`{W, b, activation}` (`relu` or `identity`): the enclosure `neuralNetwork.evaluateGraph`'s
(CORA.cpp's `ZonoNet::forward`), `Φ` the point `W x + b`, then `max(x, 0)`, a point rounded to
binary32 to nearest. The boxes `lo`, `hi` are rows (one per case) of binary32 values, the polytopes
`K` rows each of `A`, `b` with their `cases`. CORA's ReLU rows are only counted (`relu_rows`): a
run that refines with any is refused. Served at `nearest` only. `neuralNetwork.
verifyHeuristic` is `Float.SetBasedNet.computeHeuristic` (`candidate` false: CORA's `-inf`).

## Inputs
* `dops` – dtype operations
* `req` – request

## Output
* the verdict (`status`, with `x`, `y` for `sat`), the batches and the counts; the scores
-/

-- Authors:       Claude Opus 5.5
-- Written:       03-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- One layer of the chain: `W` (`m` rows), `b`, and whether a ReLU follows. -/
private structure aux_Layer (𝕋 : Type) where
  m : ℕ
  c : ℕ
  W : Mat 𝕋 m c
  b : Vec 𝕋 m
  relu : Bool

/-- The layers of the request, each reading the outputs of the one before (`n` inputs first);
the chain's output dimension. -/
private def aux_layers (dops : DtypeOps 𝕋) : ℕ → List Json → Except String (List (aux_Layer 𝕋) × ℕ)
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
    pure (⟨m, n, W, b, relu⟩ :: tail, k)

/-- The ReLU of CORA.cpp's verify, CORALean's line at the bounds of the set. -/
private def aux_relu : Relaxation 𝕋 := reluRelaxation reluSlope

/-- One layer on a zonotope of its input dimension, as `evaluateGraph` runs it. -/
private def aux_layerSet (L : aux_Layer 𝕋) (Z : Zonotope (Vec 𝕋 L.c)) : Zonotope (Vec 𝕋 L.m) :=
  let G : GraphLayer 𝕋 [L.c] L.m :=
    ⟨⟨0, Nat.zero_lt_one⟩, L.W, L.b, [], if L.relu then .elementwise aux_relu true else .identity⟩
  (GraphNet.layer G .done).evaluateGraph Z

/-- The chain on a zonotope of dimension `d`, `none` where a layer does not fit. -/
private def aux_enclose : List (aux_Layer 𝕋) → (Σ d, Zonotope (Vec 𝕋 d)) →
    Option (Σ d, Zonotope (Vec 𝕋 d))
  | [], s => some s
  | L :: rest, ⟨d, Z⟩ =>
    if h : d = L.c then aux_enclose rest ⟨L.m, (aux_layerSet L (h ▸ Z)).materialise⟩ else none

/-- The chain at a point of dimension `d`: `W x + b`, then `max(x, 0)` after a ReLU. -/
private def aux_point : List (aux_Layer 𝕋) → (Σ d, Vector 𝕋 d) → Option (Σ d, Vector 𝕋 d)
  | [], s => some s
  | L :: rest, ⟨d, x⟩ =>
    if h : d = L.c then
      let x' : Vector 𝕋 L.c := h ▸ x
      aux_point rest ⟨L.m, Vector.ofFn fun i =>
        let z := FloatOps.addUp (dotUp (L.W i) fun j => x'.get j) (L.b i)
        if L.relu then (if FloatOps.ltStrict FloatOps.zero z then z else FloatOps.zero) else z⟩
    else none

/-- `x` rounded to binary32, to nearest with ties to even, through its exact value. -/
private def aux_round32 (dops : DtypeOps 𝕋) (x : 𝕋) : 𝕋 :=
  match (dops.showExact x).splitOn "*2^" with
  | [m, e] => match m.toInt?, e.toInt? with
    | some mi, some ei =>
      match ieeeRoundToScalar IEEEFormat.binary32 "nearest" (.dy ⟨mi, ei⟩) with
      | .ok (v, _, _) => (dops.readExact "x" (.dy ⟨v.mantissa, v.exponent⟩)).toOption.getD x
      | .error _ => x
    | _, _ => x
  | _ => x

/-- The rows of the matrix `j` as vectors of length `n`, checked. -/
private def aux_rows (dops : DtypeOps 𝕋) (name : String) (n : ℕ) (j : Json) :
    Except String (List (Vec 𝕋 n)) := do
  let d ← parseMatDyn dops.readExact j
  if d.c ≠ n then throw s!"verifyZonotack: `{name}` has {d.c} columns, not the input's {n}"
  pure ((List.finRange d.r).map fun i =>
    let v : Vector 𝕋 d.c := Vector.ofFn (d.M i)
    fun j : Fin n => if h : j.val < d.c then v.get ⟨j.val, h⟩ else FloatOps.zero)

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
    margin := ← aux_scalar dops req "verified_margin"
    project := ← aux_bool req "project_stale_factors" true
    smoothing := ← aux_scalar dops req "frad_smoothing"
    offset := ← aux_scalar dops req "heuristic_gradient" }

/-- A stored vector on the wire. -/
private def aux_vec (dops : DtypeOps 𝕋) {n : ℕ} (v : Vector 𝕋 n) : Json :=
  printVec dops.showExact fun j => v.get j

/-- The batches on the wire: objects of `sets`, per set `x`, `r`, `case` and its lower bounds
`lower`. -/
private def aux_batches (dops : DtypeOps 𝕋) {n : ℕ}
    (bs : List (List (Vector 𝕋 n × Vector 𝕋 n × ℕ × Array 𝕋))) : Json :=
  Json.arr (bs.map fun batch => Json.mkObj [("sets", Json.arr (batch.map fun (x, r, c, lw) =>
    Json.mkObj [("x", aux_vec dops x), ("r", aux_vec dops r), ("case", Lean.toJson c),
      ("lower", aux_vec dops (Vector.ofFn (n := lw.size) fun i => lw[i]))]).toArray)]).toArray


/-- A list of scalars of the request: a column vector, empty for none. -/
private def aux_list (dops : DtypeOps 𝕋) (req : Json) (name : String) : Except String (List 𝕋) := do
  let ⟨m, v⟩ ← parseVecDyn dops.readExact (← field req name)
  pure ((List.finRange m).map v)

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


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `neuralNetwork.verifyZonotack`: `Float.SetBasedNet.verify` on the chain and the property of
the request; `status` (`sat`, `unsat`, `unknown`), `x`, `y` for `sat`, `batches`, the counts. -/
def verifyZonotackOp (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  let op := "verifyZonotack"
  dops.requireUnguaranteed s!"neuralNetwork.{op}"
  checkFields op req ["layers", "lo", "hi", "A", "b", "K", "cases", "mini_batch_size",
    "max_verif_iter", "verify_dequeue_type", "verify_enqueue_type", "bab_falsification_method",
    "falsification_order", "root_check_first", "max_candidates", "num_splits", "num_dimensions",
    "input_split_heuristic", "refinement_max_iter", "refinement_min_move",
    "polytope_bound_approx_max_iter", "verified_margin", "project_stale_factors", "frad_smoothing",
    "heuristic_gradient", "num_relu_constraints", "relu_constraints_all"]
  -- the boxes, the chain and the polytopes
  let ld ← parseMatDyn dops.readExact (← field req "lo")
  let n := ld.c
  let lo ← aux_rows dops "lo" n (← field req "lo")
  let hi ← aux_rows dops "hi" n (← field req "hi")
  if lo.length ≠ hi.length then throw s!"{op}: `lo` and `hi` need one row per case each"
  let round32 := aux_round32 dops
  if (lo ++ hi).any fun v => (List.finRange n).any fun j => !(FloatOps.le (round32 (v j)) (v j) &&
      FloatOps.le (v j) (round32 (v j))) then
    throw s!"{op}: the boxes must hold binary32 values"
  let (layers, k) ← aux_layers dops n (← arrField req "layers").toList
  let Kr ← natField req "K"
  let Ad ← parseMatDyn dops.readExact (← field req "A")
  if Ad.c ≠ k then throw s!"{op}: `A` has {Ad.c} columns, not the network's {k} outputs"
  let bv ← parseVecFixed dops.readExact Ad.r (← field req "b")
  let cases := (← natArrField req "cases").toList
  if Kr = 0 ∨ Ad.r ≠ cases.length * Kr then
    throw s!"{op}: `A` needs `K` > 0 rows for each of the {cases.length} polytopes of `cases`"
  if cases.any (· ≥ lo.length) then throw s!"{op}: a polytope of a case without a box"
  let o ← aux_options dops req
  -- the network's enclosure and function
  let none₀ : Zonotope (Vec 𝕋 k) :=
    ⟨0, fun _ => FloatOps.zero, Fin.elim0, ⟨fun _ => FloatOps.zero, fun _ => FloatOps.zero⟩⟩
  let enclose : Zonotope (Vec 𝕋 n) → Zonotope (Vec 𝕋 k) := fun Z =>
    match aux_enclose layers ⟨n, Z⟩ with
    | some ⟨d, Y⟩ => if h : d = k then h ▸ Y else none₀
    | none => none₀
  let Φ : Vec 𝕋 n → Vec 𝕋 k := fun x =>
    match aux_point layers ⟨n, Vector.ofFn x⟩ with
    | some ⟨d, y⟩ => if h : d = k then fun i => (h ▸ y).get i else fun _ => FloatOps.zero
    | none => fun _ => FloatOps.zero
  -- the polytopes, `K` rows each
  let P := cases.length
  let A : Fin P → Mat 𝕋 Kr k := fun p r j =>
    if h : p.val * Kr + r.val < Ad.r ∧ j.val < Ad.c then Ad.M ⟨_, h.1⟩ ⟨j.val, h.2⟩
    else FloatOps.zero
  let b : Fin P → Vec 𝕋 Kr := fun p r => if h : p.val * Kr + r.val < Ad.r then bv ⟨_, h⟩
    else FloatOps.zero
  let pc : Fin P → ℕ := fun p => cases.getD p.val 0
  -- the run; CORA's ReLU rows (all ReLU neurons for inf) are counted, never built
  let run := SetBasedNet.verify enclose Φ round32 lo hi A b pc o
  let reluAll ← aux_bool req "relu_constraints_all" false
  let reluCount ← aux_nat req "num_relu_constraints" 0
  let reluRows := if reluAll then (layers.filter (·.relu)).foldr (fun L acc => L.m + acc) 0
    else reluCount
  if reluRows > 0 ∧ run.refinedChildren > 0 then
    throw s!"{op}: the run refines with {reluRows} ReLU rows, which this op does not model"
  let status := if run.falsified.isSome then "sat" else if run.verified then "unsat" else "unknown"
  let found : List (String × Json) := match run.falsified with
    | some (x, y) => [("x", printVec dops.showExact x), ("y", printVec dops.showExact y)]
    | none => []
  pure ([("status", Json.str status)] ++ found ++
    [("batches", aux_batches dops run.batches), ("iterations", Lean.toJson run.iterations),
      ("boxes", Lean.toJson run.boxes), ("check_verified", Lean.toJson run.checkVerified),
      ("empty_children", Lean.toJson run.emptyChildren),
      ("point_children", Lean.toJson run.pointChildren),
      ("refined_children", Lean.toJson run.refinedChildren),
      ("queue_peak", Lean.toJson run.queuePeak), ("relu_rows", Lean.toJson reluRows)])

/-- `neuralNetwork.verifyHeuristic`: the scores of the heuristic `name` on the bounds `l`, `u`, the
errors `er`, the sensitivities `sens` and the gradients `grad` (absent: zero), with the ids split
before (`splits`, signed) from `first_id`; `score` and `candidate`. -/
def verifyHeuristicOp (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  let op := "verifyHeuristic"
  dops.requireUnguaranteed s!"neuralNetwork.{op}"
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
  -- the boxes, the chain and the polytopes, as for verifyZonotack
  let ld ← parseMatDyn dops.readExact (← field req "lo")
  let n := ld.c
  let lo ← aux_rows dops "lo" n (← field req "lo")
  let hi ← aux_rows dops "hi" n (← field req "hi")
  if lo.length ≠ hi.length then throw s!"{op}: `lo` and `hi` need one row per case each"
  -- binary32 boxes: CORA.cpp's search intervals are then the property's
  let round32 := aux_round32 dops
  if (lo ++ hi).any fun v => (List.finRange n).any fun j => !(FloatOps.le (round32 (v j)) (v j) &&
      FloatOps.le (v j) (round32 (v j))) then
    throw s!"{op}: the boxes must hold binary32 values"
  let (layers, k) ← aux_layers dops n (← arrField req "layers").toList
  let Kr ← natField req "K"
  let Ad ← parseMatDyn dops.readExact (← field req "A")
  if Ad.c ≠ k then throw s!"{op}: `A` has {Ad.c} columns, not the network's {k} outputs"
  let bv ← parseVecFixed dops.readExact Ad.r (← field req "b")
  let cases := (← natArrField req "cases").toList
  if Kr = 0 ∨ Ad.r ≠ cases.length * Kr then
    throw s!"{op}: `A` needs `K` > 0 rows for each of the {cases.length} polytopes of `cases`"
  if cases.any (· ≥ lo.length) then throw s!"{op}: a polytope of a case without a box"
  let P := cases.length
  let A : Fin P → Mat 𝕋 Kr k := fun p r j =>
    if h : p.val * Kr + r.val < Ad.r ∧ j.val < Ad.c then Ad.M ⟨_, h.1⟩ ⟨j.val, h.2⟩
    else FloatOps.zero
  let b : Fin P → Vec 𝕋 Kr := fun p r => if h : p.val * Kr + r.val < Ad.r then bv ⟨_, h⟩
    else FloatOps.zero
  let pc : Fin P → ℕ := fun p => cases.getD p.val 0
  -- the network: its function (the confirm check's), and its layers as rows for the gradient
  let Φ : Vec 𝕋 n → Vec 𝕋 k := fun x =>
    match aux_point layers ⟨n, Vector.ofFn x⟩ with
    | some ⟨d, y⟩ => if h : d = k then fun i => (h ▸ y).get i else fun _ => FloatOps.zero
    | none => fun _ => FloatOps.zero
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

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
