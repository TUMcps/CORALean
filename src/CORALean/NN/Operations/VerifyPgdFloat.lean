module

public import CORALean.NN.Definitions.PgdOptionsFloat
public import CORALean.NN.Definitions.PgdRowFloat
public import CORALean.NN.Definitions.PgdRunFloat
public import CORALean.Global.Float.Sqrt
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `SetBasedNet.verifyPgd`: the attacks of verify over floats, in CORA.cpp's order

CORA.cpp's attacks `"pgd"` (projected gradient descent), `"fgsm"` and `"center"` of verify
(`priv_verify_attacks.cpp`) on a chain of dense layers, operation by operation, in its
deterministic mode: a fixed number of rounds instead of the deadline, the uniform draws taken
from outside. A round draws its restarts, takes sign steps on the objective (the excess of the
violated rows of the case's best polytope plus a tenth of its worst row, back through the layers),
projected into the interval, then Adam's polish and the hops; every step's points of a loss at
most zero go to the confirm check, the least loss first. Sums nest to the right, as CORA.cpp's
lean backend computes them; `Φ` is the network's output, the confirm check's float64 network.

## Inputs
* `layers` – the chain's layers: rows of `W`, `b` and whether a ReLU follows
* `Φ` – the network's function
* `round32` – rounding to binary32
* `lo` – lower ends of the intervals, one per case
* `hi` – upper ends of the intervals
* `A` – rows of the unsafe polytopes, `P` polytopes of `K` rows
* `b` – offsets of the rows
* `pc` – the case of each polytope
* `o` – the options
* `draws` – the uniform draws in the order the attack takes them, a row per sample

## Output
* the confirmed point and its output, the counts and every descent

-/

-- Authors:       Claude Opus 5.5
-- Written:       16-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n k P K : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The natural number `m` as a float, by `m` exact additions of one. -/
@[step_of SetBasedNet.verifyPgd]
def SetBasedNet.step_count : ℕ → 𝕋
  | 0 => zero
  | m + 1 => addUp (SetBasedNet.step_count m) one

/-- The decimal `a / d` of CORA.cpp's literals (`0.1`, `0.9`, `0.999`, `0.001`): the quotient of
two exact naturals, the literal's value at round-to-nearest. -/
@[step_of SetBasedNet.verifyPgd]
def SetBasedNet.step_decimal (a d : ℕ) : 𝕋 :=
  divUp (SetBasedNet.step_count a) (SetBasedNet.step_count d)

/-- `-1`, `0` or `1`: the sign of `a`, `0` at zero. -/
@[step_of SetBasedNet.verifyPgd]
def SetBasedNet.step_signum (a : 𝕋) : 𝕋 :=
  if ltStrict zero a then one else if ltStrict a zero then neg one else zero

/-- `a < b`, `none` being CORA.cpp's infinity. -/
@[step_of SetBasedNet.verifyPgd]
def SetBasedNet.step_below : Option 𝕋 → Option 𝕋 → Bool
  | some a, some c => ltStrict a c
  | some _, none => true
  | none, _ => false

/-- `a ≤ b`, `none` being CORA.cpp's infinity. -/
@[step_of SetBasedNet.verifyPgd]
def SetBasedNet.step_atMost : Option 𝕋 → Option 𝕋 → Bool
  | some a, some c => le a c
  | _, none => true
  | none, some _ => false

/-- The index of the first least value (`argsort`'s first, `min`'s value); `none` for none. -/
@[step_of SetBasedNet.verifyPgd]
def SetBasedNet.step_firstLeast (xs : List (Option 𝕋)) : Option (ℕ × Option 𝕋) :=
  xs.zipIdx.foldl (fun m (x, i) => match m with
    | none => some (i, x)
    | some (j, a) => if SetBasedNet.step_below x a then some (i, x) else some (j, a)) none

/-- The index of the first largest value, `0` for none. -/
@[step_of SetBasedNet.verifyPgd]
def SetBasedNet.step_firstLargest (xs : Array 𝕋) : ℕ :=
  (xs.toList.zipIdx.foldl (fun m (x, i) => match m with
    | none => some (i, x)
    | some (j, a) => if ltStrict a x then some (i, x) else some (j, a)) none).elim 0 (·.1)

/-- The rows in the order of a stable ascending `argsort` of their values. -/
@[step_of SetBasedNet.verifyPgd]
def SetBasedNet.step_order (xs : Array (Option 𝕋)) : List ℕ :=
  (List.range xs.size).mergeSort fun i j =>
    SetBasedNet.step_atMost (xs.getD i none) (xs.getD j none)

/-- The entries of `xs` at the indices, in their order (`take`). -/
@[step_of SetBasedNet.verifyPgd]
def SetBasedNet.step_pick {α : Type} (xs : Array α) (idx : List ℕ) : Array α :=
  (idx.filterMap fun i => xs[i]?).toArray

/-- `max(x, lo)`, then `min(·, hi)`: CORA.cpp's projection into the interval, entry by entry. -/
@[step_of SetBasedNet.verifyPgd]
def SetBasedNet.step_clamp (r : SetBasedNet.PgdRow 𝕋 n) (x : Vector 𝕋 n) : Vector 𝕋 n :=
  Vector.ofFn fun j =>
    let a := if ltStrict (r.lo.get j) (x.get j) then x.get j else r.lo.get j
    if ltStrict a (r.hi.get j) then a else r.hi.get j

/-- The forward pass of the chain at `x`: per layer the input of its activation `W h + b`, then
`max(z, 0)` after a ReLU; the inputs of the activations and the output. -/
@[step_of SetBasedNet.verifyPgd]
def SetBasedNet.step_forward (layers : List (Array (Array 𝕋) × Array 𝕋 × Bool)) (x : Array 𝕋) :
    List (Array 𝕋) × Array 𝕋 :=
  layers.foldl (fun (pre, h) (W, b, relu) =>
    let z := Array.ofFn fun i : Fin W.size =>
      addUp (sumUp fun j : Fin (W[i]).size => mulUp (h.getD j zero) (W[i])[j]) (b.getD i zero)
    (pre ++ [z], if relu then z.map fun v => if ltStrict zero v then v else zero else z)) ([], x)

/-- The gradient `g` at the output back through the layers: times `z > 0` through a ReLU, then
`Wᵀ g`, each sum over the outputs of the layer. -/
@[step_of SetBasedNet.verifyPgd]
def SetBasedNet.step_backward (layers : List (Array (Array 𝕋) × Array 𝕋 × Bool))
    (pre : List (Array 𝕋)) (g : Array 𝕋) : Array 𝕋 :=
  (layers.zip pre).foldr (fun ((W, _, relu), z) g =>
    let g' := if relu then Array.ofFn fun i : Fin g.size =>
      mulUp g[i] (if ltStrict zero (z.getD i zero) then one else zero) else g
    Array.ofFn fun c : Fin (W.getD 0 #[]).size =>
      sumUp fun i : Fin W.size => mulUp (g'.getD i zero) ((W[i]).getD c zero)) g

/-- The rows `A_p,r y - b_p,r` of every polytope at the output `y`. -/
@[step_of SetBasedNet.verifyPgd]
def SetBasedNet.step_margins (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (y : Array 𝕋) :
    Array (Array 𝕋) :=
  Array.ofFn fun p : Fin P => Array.ofFn fun r : Fin K =>
    subUp (sumUp fun j : Fin k => mulUp (y.getD j zero) (A p r j)) (b p r)

/-- The loss of case `c` at the margins: the least over its polytopes of their worst row. -/
@[step_of SetBasedNet.verifyPgd]
def SetBasedNet.step_lossOf (pc : Fin P → ℕ) (margin : Array (Array 𝕋)) (c : ℕ) : Option 𝕋 :=
  ((SetBasedNet.step_firstLeast ((List.finRange P).filterMap fun p =>
    if pc p == c then some (some ((margin.getD p #[]).getD
      (SetBasedNet.step_firstLargest (margin.getD p #[])) zero)) else none)).bind (·.2))

/-- The objective at `x` of case `c`: its loss and its gradient, toward the target's polytope or
the case's first best one by the excess of its violated rows plus a tenth of its worst row. -/
@[step_of SetBasedNet.verifyPgd]
def SetBasedNet.step_objective (layers : List (Array (Array 𝕋) × Array 𝕋 × Bool))
    (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ) (x : Vector 𝕋 n) (c : ℕ)
    (target : Option ℕ) : Option 𝕋 × Vector 𝕋 n :=
  -- 1. the forward pass, the inputs of the activations kept, and the margins
  let (pre, h) := SetBasedNet.step_forward layers x.toArray
  let margin := SetBasedNet.step_margins A b h
  let tenth : 𝕋 := SetBasedNet.step_decimal 1 10
  let worst (p : ℕ) : 𝕋 :=
    (margin.getD p #[]).getD (SetBasedNet.step_firstLargest (margin.getD p #[])) zero
  -- 2. per polytope the violated rows' excess plus a tenth of its worst row
  let value (p : ℕ) : 𝕋 := addUp (sumUp fun r : Fin K =>
      let m := (margin.getD p #[]).getD r zero
      if ltStrict zero m then m else zero) (mulUp (worst p) tenth)
  -- 3. the polytope aimed at: the target, else the case's first best one (0 for none)
  let mine := (List.finRange P).map fun p => if pc p == c then some (value p) else none
  let best := target.getD ((SetBasedNet.step_firstLeast mine).elim 0 (·.1))
  -- 4. its rows' weights: one where violated, plus a tenth at its first worst row
  let rows := margin.getD best #[]
  let w := SetBasedNet.step_firstLargest rows
  let weight (r : ℕ) : 𝕋 :=
    addUp (if ltStrict zero (rows.getD r zero) then one else zero)
      (mulUp (if r == w then one else zero) tenth)
  -- 5. the gradient at the output, back through the layers
  let gout : Array 𝕋 := Array.ofFn fun j : Fin k => sumUp fun r : Fin K =>
    mulUp (weight r.val) (if h : best < P then A ⟨best, h⟩ r j else zero)
  let g := SetBasedNet.step_backward layers pre gout
  (SetBasedNet.step_lossOf pc margin c, Vector.ofFn fun j => g.getD j zero)

/-- CORA.cpp's default confirm: the point rounded to binary32 lies in a case's box and its output
`Φ x` in a polytope of that case, each row summed from the left. -/
@[step_of SetBasedNet.verifyPgd]
def SetBasedNet.step_confirmPoint (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : 𝕋 → 𝕋)
    (lo hi : List (Vec 𝕋 n)) (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ)
    (x : Vector 𝕋 n) : Option (Vec 𝕋 n × Vec 𝕋 k) :=
  let x32 : Vector 𝕋 n := x.map round32
  let y : Vector 𝕋 k := Vector.ofFn (Φ fun j => x32.get j)
  let hits := ((lo.zip hi).zipIdx).any fun ((l, u), c) =>
    (List.finRange n).all (fun i =>
      le (round32 (l i)) (x32.get i) && le (x32.get i) (round32 (u i)))
      && (List.finRange P).any fun p => pc p == c && (List.finRange K).all fun r =>
        le ((List.finRange k).foldl (fun s j => addUp s (mulUp (A p r j) (y.get j))) zero) (b p r)
  if hits then some (fun j => x32.get j, fun j => y.get j) else none

/-- `priv_confirm_rows`: the rows of a loss at most zero, the least first (stable), at most
`m` of them confirmed in turn; the first confirmed and the checks made. -/
@[step_of SetBasedNet.verifyPgd]
def SetBasedNet.step_confirmRows (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : 𝕋 → 𝕋)
    (lo hi : List (Vec 𝕋 n)) (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ)
    (m : ℕ) (xs : Array (Vector 𝕋 n)) (loss : Array (Option 𝕋)) :
    Option (Vec 𝕋 n × Vec 𝕋 k) × ℕ :=
  let rows := ((List.range xs.size).filter fun i => match loss.getD i none with
    | some v => le v zero
    | none => false).mergeSort fun i j =>
      SetBasedNet.step_atMost (loss.getD i none) (loss.getD j none)
  (rows.take m).foldl (fun (found, checks) i => match found, xs[i]? with
    | none, some x => (SetBasedNet.step_confirmPoint Φ round32 lo hi A b pc x, checks + 1)
    | _, _ => (found, checks)) (none, 0)

/-- Row `i` of `v`, zero beyond its rows. -/
@[step_of SetBasedNet.verifyPgd]
def SetBasedNet.step_row (v : Array (Vector 𝕋 n)) (i : ℕ) : Vector 𝕋 n :=
  v.getD i (Vector.replicate n zero)

/-- `u f + v g`, row by row and entry by entry (CORA.cpp's running means). -/
@[step_of SetBasedNet.verifyPgd]
def SetBasedNet.step_mix (u v : Array (Vector 𝕋 n)) (f g : 𝕋) : Array (Vector 𝕋 n) :=
  Array.ofFn fun i : Fin u.size => Vector.ofFn fun j =>
    addUp (mulUp ((u[i]).get j) f) (mulUp ((SetBasedNet.step_row v i).get j) g)

/-- Every entry of `v` times `f`. -/
@[step_of SetBasedNet.verifyPgd]
def SetBasedNet.step_scale (v : Array (Vector 𝕋 n)) (f : 𝕋) : Array (Vector 𝕋 n) :=
  v.map fun a => a.map fun e => mulUp e f

/-- One step of `aux_descend` from `x` (its losses `loss` and gradients `g`): Adam's direction in
the polish, else the sign of the running mean (momentum) or of the gradient, times the step, then
projected; the moments and the step after it. -/
@[step_of SetBasedNet.verifyPgd]
def SetBasedNet.step_move (o : SetBasedNet.PgdOptions 𝕋) (rows : Array (SetBasedNet.PgdRow 𝕋 n))
    (adam : Bool) (s : ℕ) (x g alpha mean sq : Array (Vector 𝕋 n)) :
    Array (Vector 𝕋 n) × Array (Vector 𝕋 n) × Array (Vector 𝕋 n) × Array (Vector 𝕋 n) :=
  let row := SetBasedNet.step_row (n := n)
  -- 1. the moments: Adam's two, or the running mean of the momentum
  let mom := ltStrict zero o.momentum
  let mean := if adam then SetBasedNet.step_mix mean g (SetBasedNet.step_decimal 9 10)
      (SetBasedNet.step_decimal 1 10)
    else if mom then SetBasedNet.step_mix mean g o.momentum (subUp one o.momentum) else mean
  let sq := if adam then SetBasedNet.step_mix sq (g.map fun v => v.map fun e => mulUp e e)
      (SetBasedNet.step_decimal 999 1000) (SetBasedNet.step_decimal 1 1000) else sq
  -- 2. the bias corrections of step s
  let c1 := divUp one (subUp one (o.beta1Pow.getD s zero))
  let c2 := divUp one (subUp one (o.beta2Pow.getD s zero))
  -- 3. the step: x - alpha dir, dir Adam's or a sign, projected into the row's interval
  let x' := Array.ofFn fun i : Fin rows.size => SetBasedNet.step_clamp rows[i] (Vector.ofFn fun j =>
    let dir := if adam then divUp (mulUp ((row mean i).get j) c1)
        (addUp (sqrtUp 64 (mulUp ((row sq i).get j) c2)) o.adamFloor)
      else SetBasedNet.step_signum ((row (if mom then mean else g) i).get j)
    subUp ((row x i).get j) (mulUp ((row alpha i).get j) dir))
  -- 4. the step after it: times 0.999 in the polish, else times pgd_step_decay below one
  let alpha := if adam then SetBasedNet.step_scale alpha (SetBasedNet.step_decimal 999 1000)
    else if ltStrict o.stepDecay one then SetBasedNet.step_scale alpha o.stepDecay else alpha
  (x', mean, sq, alpha)

/-- `aux_descend`: `steps` steps of the rows from `x` on the objective, the best point of each row
kept (with hops or the polish), the points before each step of a loss at most zero confirmed; the
descent recorded at its end. -/
@[step_of SetBasedNet.verifyPgd]
def SetBasedNet.step_descend (layers : List (Array (Array 𝕋) × Array 𝕋 × Bool))
    (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : 𝕋 → 𝕋) (lo hi : List (Vec 𝕋 n))
    (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ)
    (o : SetBasedNet.PgdOptions 𝕋) (rows : Array (SetBasedNet.PgdRow 𝕋 n)) (decayed : ℕ → Bool)
    (adam : Bool) (steps : ℕ) (x bx : Array (Vector 𝕋 n)) (bl : Array (Option 𝕋))
    (run : SetBasedNet.PgdRun 𝕋 n k) :
    Array (Vector 𝕋 n) × Array (Vector 𝕋 n) × Array (Option 𝕋) × SetBasedNet.PgdRun 𝕋 n k :=
  -- 1. the steps: the polish's own size or the row's fraction, times the radius; no moments
  let alpha := rows.map fun r => Vector.ofFn fun j =>
    mulUp (r.radius.get j) (if adam then o.polishStep else r.fraction)
  let zeros := rows.map fun _ => Vector.replicate n (zero : 𝕋)
  let keep := 0 < o.hops || 0 < o.polishSteps
  let (x, bx, bl, _, _, _, run) := (List.range steps).foldl
    (fun (x, bx, bl, alpha, mean, sq, run) s =>
    if run.found.isSome then (x, bx, bl, alpha, mean, sq, run) else
    -- 2. the decay of this step, the objective at x and the best point of each row
    let alpha := if decayed s then SetBasedNet.step_scale alpha o.decay else alpha
    let obj := Array.ofFn fun i : Fin rows.size =>
      SetBasedNet.step_objective layers A b pc (SetBasedNet.step_row x i) rows[i].case
        (if o.targeted then some rows[i].target else none)
    let loss := obj.map (·.1)
    let better (i : ℕ) := keep && SetBasedNet.step_below (loss.getD i none) (bl.getD i none)
    let bx := Array.ofFn fun i : Fin rows.size =>
      SetBasedNet.step_row (if better i then x else bx) i
    let bl := Array.ofFn fun i : Fin rows.size =>
      if better i then loss.getD i none else bl.getD i none
    -- 3. the step, then the counts and the candidates of the points before it
    let (x', mean, sq, alpha) := SetBasedNet.step_move o rows adam s x (obj.map (·.2)) alpha mean sq
    let (found, checks) :=
      SetBasedNet.step_confirmRows Φ round32 lo hi A b pc o.maxCandidates x loss
    let run' : SetBasedNet.PgdRun 𝕋 n k :=
      { run with
        iterations := run.iterations + 1
        evaluations := run.evaluations + rows.size
        candidates := run.candidates + checks
        found := found }
    (x', bx, bl, alpha, mean, sq, run'))
    (x, bx, bl, alpha, zeros, zeros, run)
  (x, bx, bl, { run with descents := run.descents ++ [(x, bx, bl)] })

/-- The draw of the run: the next matrix of `draws` (a row per sample), zero beyond it. -/
@[step_of SetBasedNet.verifyPgd]
def SetBasedNet.step_draw (draws : List (Array (Vector 𝕋 n))) (run : SetBasedNet.PgdRun 𝕋 n k) :
    Array (Vector 𝕋 n) × SetBasedNet.PgdRun 𝕋 n k :=
  (draws.getD run.drawn #[], { run with drawn := run.drawn + 1 })

/-- `aux_polish`: once a best loss is within `kPolishGate`, Adam's `pgd_polish_steps` steps from
the `pgd_polish_keep` best points of the rows. -/
@[step_of SetBasedNet.verifyPgd]
def SetBasedNet.step_polish (layers : List (Array (Array 𝕋) × Array 𝕋 × Bool))
    (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : 𝕋 → 𝕋) (lo hi : List (Vec 𝕋 n))
    (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ)
    (o : SetBasedNet.PgdOptions 𝕋) (rows : Array (SetBasedNet.PgdRow 𝕋 n))
    (bx : Array (Vector 𝕋 n)) (bl : Array (Option 𝕋)) (run : SetBasedNet.PgdRun 𝕋 n k) :
    SetBasedNet.PgdRun 𝕋 n k :=
  let least := (SetBasedNet.step_firstLeast bl.toList).bind (·.2)
  if o.polishSteps = 0 || !SetBasedNet.step_atMost least (some o.polishGate) then run else
  -- the best rows, their points and losses
  let order := (SetBasedNet.step_order bl).take o.polishKeep
  let px := SetBasedNet.step_pick bx order
  (SetBasedNet.step_descend layers Φ round32 lo hi A b pc o (SetBasedNet.step_pick rows order)
    (fun _ => false) true o.polishSteps px px (SetBasedNet.step_pick bl order) run).2.2.2

/-- One hop: the `pgd_hop_keep` best points jump by `w r · jump` (the draw `w`), descend
`pgd_hop_steps` steps (and are polished every `pgd_polish_every` hops); the best of the round and
the hop's replace the round's best, the rows of the best points going along. -/
@[step_of SetBasedNet.verifyPgd]
def SetBasedNet.step_hop (layers : List (Array (Array 𝕋) × Array 𝕋 × Bool))
    (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : 𝕋 → 𝕋) (lo hi : List (Vec 𝕋 n))
    (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ)
    (o : SetBasedNet.PgdOptions 𝕋) (draws : List (Array (Vector 𝕋 n)))
    (hop : ℕ)
    (st : Array (Vector 𝕋 n) × Array (Option 𝕋) × Array (SetBasedNet.PgdRow 𝕋 n) ×
      SetBasedNet.PgdRun 𝕋 n k) :
    Array (Vector 𝕋 n) × Array (Option 𝕋) × Array (SetBasedNet.PgdRow 𝕋 n) ×
      SetBasedNet.PgdRun 𝕋 n k :=
  let (bx, bl, rows, run) := st
  if run.found.isSome then st else
  -- 1. the best points and their rows, the draw and the jump of this hop
  let order := (SetBasedNet.step_order bl).take (min o.hopKeep rows.size)
  let h := SetBasedNet.step_pick rows order
  let (w, run) := SetBasedNet.step_draw draws run
  let jump := o.hopJumps.getD (hop % o.hopJumps.length) zero
  -- 2. the jump from the best points, projected, and its descent
  let start := SetBasedNet.step_pick bx order
  let hx := Array.ofFn fun i : Fin h.size => SetBasedNet.step_clamp h[i] (Vector.ofFn fun j =>
    addUp ((SetBasedNet.step_row start i).get j)
      (mulUp (mulUp ((SetBasedNet.step_row w i).get j) (h[i].radius.get j)) jump))
  let (_, hbx, hbl, run) := SetBasedNet.step_descend layers Φ round32 lo hi A b pc o h
    (fun _ => false) false o.hopSteps hx hx (h.map fun _ => none) run
  if run.found.isSome then (bx, bl, rows, run) else
  -- 3. the polish every pgd_polish_every hops
  let run := if (hop + 1) % o.polishEvery == 0 then
    SetBasedNet.step_polish layers Φ round32 lo hi A b pc o h hbx hbl run else run
  if run.found.isSome then (bx, bl, rows, run) else
  -- 4. the elite: the best of both replace the round's, each point with its row
  let top := (SetBasedNet.step_order (bl ++ hbl)).take bl.size
  (SetBasedNet.step_pick (bx ++ hbx) top, SetBasedNet.step_pick (bl ++ hbl) top,
    SetBasedNet.step_pick (rows ++ h) top, run)

/-- One round: the restarts drawn (the first sample of each interval at its center in round 0),
their descent, the last iterate confirmed, the polish and the hops. -/
@[step_of SetBasedNet.verifyPgd]
def SetBasedNet.step_round (layers : List (Array (Array 𝕋) × Array 𝕋 × Bool))
    (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : 𝕋 → 𝕋) (lo hi : List (Vec 𝕋 n))
    (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ)
    (o : SetBasedNet.PgdOptions 𝕋) (draws : List (Array (Vector 𝕋 n)))
    (rows : Array (SetBasedNet.PgdRow 𝕋 n)) (decayed : ℕ → Bool) (run : SetBasedNet.PgdRun 𝕋 n k)
    (round : ℕ) : SetBasedNet.PgdRun 𝕋 n k :=
  if run.found.isSome then run else
  -- 1. the uniform restarts lo + u (hi - lo), the first ones at their centers in round 0
  let (u, run) := SetBasedNet.step_draw draws run
  let x := Array.ofFn fun i : Fin rows.size =>
    if round == 0 && rows[i].first then rows[i].center else Vector.ofFn fun j =>
      addUp (rows[i].lo.get j)
        (mulUp ((SetBasedNet.step_row u i).get j) (subUp (rows[i].hi.get j) (rows[i].lo.get j)))
  -- 2. the descent, then the last iterate's candidates
  let (x, bx, bl, run) := SetBasedNet.step_descend layers Φ round32 lo hi A b pc o rows decayed
    false o.steps x x (rows.map fun _ => none) run
  if run.found.isSome then run else
  let loss := Array.ofFn fun i : Fin rows.size =>
    SetBasedNet.step_lossOf pc (SetBasedNet.step_margins A b
      (Array.ofFn (Φ fun j => (SetBasedNet.step_row x i).get j))) rows[i].case
  let (found, checks) :=
    SetBasedNet.step_confirmRows Φ round32 lo hi A b pc o.maxCandidates x loss
  let run := { run with found := found, candidates := run.candidates + checks }
  if run.found.isSome then run else
  -- 3. the polish, then the hops
  let run := SetBasedNet.step_polish layers Φ round32 lo hi A b pc o rows bx bl run
  ((List.range o.hops).foldl (fun st hop =>
    SetBasedNet.step_hop layers Φ round32 lo hi A b pc o draws hop st) (bx, bl, rows, run)).2.2.2

/-- `aux_rows`: per interval (with `pgd_targeted` per interval and polytope of its case) `per`
samples, the first of each interval marked, their step fractions cycled over the sizes. -/
@[step_of SetBasedNet.verifyPgd]
def SetBasedNet.step_rows (lo hi : List (Vec 𝕋 n)) (pc : Fin P → ℕ)
    (o : SetBasedNet.PgdOptions 𝕋) : Array (SetBasedNet.PgdRow 𝕋 n) :=
  -- 1. the groups: the intervals, or each with the polytopes of its case
  let boxes := List.range (min lo.length hi.length)
  let groups := if o.targeted then boxes.flatMap fun c =>
      (List.finRange P).filterMap fun p => if pc p == c then some (c, p.val) else none
    else boxes.map fun c => (c, 0)
  let per := max 1 (min o.restarts (o.attackBatch / max 1 groups.length))
  let zeroV : Vec 𝕋 n := fun _ => zero
  -- 2. per samples of each group, the first of a new interval marked
  (groups.zipIdx.flatMap fun ((c, p), g) => (List.range per).map fun j =>
    let l : Vector 𝕋 n := Vector.ofFn (lo.getD c zeroV)
    let u : Vector 𝕋 n := Vector.ofFn (hi.getD c zeroV)
    { lo := l, hi := u, case := c, target := p
      radius := Vector.ofFn fun i => mulUp (subUp (u.get i) (l.get i)) (half one)
      center := Vector.ofFn fun i => mulUp (addUp (l.get i) (u.get i)) (half one)
      first := j == 0 && (g == 0 || (groups.getD (g - 1) (0, 0)).1 != c)
      fraction := o.sizes.getD (j % o.sizes.length) zero }).toArray


-- =====================================  MAIN DEFINITION  ====================================== --

/-- CORA.cpp's attacks `"pgd"` and `"fgsm"` (by their options), or `"center"`, in its order. -/
def SetBasedNet.verifyPgd (layers : List (Array (Array 𝕋) × Array 𝕋 × Bool))
    (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : 𝕋 → 𝕋) (lo hi : List (Vec 𝕋 n))
    (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ)
    (o : SetBasedNet.PgdOptions 𝕋) (draws : List (Array (Vector 𝕋 n))) :
    SetBasedNet.PgdRun 𝕋 n k :=
  let run₀ : SetBasedNet.PgdRun 𝕋 n k := ⟨none, 0, 0, 0, [], 0⟩
  -- 1. the attack "center": the center of every interval, once
  if o.center then
    let zeroV : Vec 𝕋 n := fun _ => zero
    let cases := List.range (min lo.length hi.length)
    let x : Array (Vector 𝕋 n) := (cases.map fun c => Vector.ofFn fun i =>
      mulUp (addUp (lo.getD c zeroV i) (hi.getD c zeroV i)) (half one)).toArray
    let loss := Array.ofFn fun i : Fin x.size => SetBasedNet.step_lossOf pc
      (SetBasedNet.step_margins A b (Array.ofFn (Φ fun j => x[i].get j))) i.val
    let (found, checks) :=
      SetBasedNet.step_confirmRows Φ round32 lo hi A b pc o.maxCandidates x loss
    { run₀ with found := found, iterations := 1, evaluations := x.size, candidates := checks }
  else
  -- 2. the rows, and the steps that decay: ⌊f · steps⌋ of each fraction f of pgd_decay_at
  let rows := SetBasedNet.step_rows lo hi pc o
  let decayed (s : ℕ) : Bool := o.decayAt.any fun f =>
    let v := mulUp f (SetBasedNet.step_count o.steps)
    le (SetBasedNet.step_count s) v && ltStrict v (SetBasedNet.step_count (s + 1))
  -- 3. the rounds
  (List.range o.rounds).foldl (SetBasedNet.step_round layers Φ round32 lo hi A b pc o draws rows
    decayed) run₀

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
