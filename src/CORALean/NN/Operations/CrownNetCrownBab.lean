module

public import CORALean.NN.Definitions.CrownBab
public import CORALean.NN.Operations.CrownNetGuidedBound
public import CORALean.NN.Operations.CrownNetRootNode
public import CORALean.Global.StepOf

@[expose] public section

/-!
# Branch and bound over ReLU splits with CROWN's bound

CORA.cpp's `priv_crown_bab`: the property's rows over one box, `A y > b` in some row. A node fixes
the sides of some ReLU neurons; its bound is CROWN's with a multiplier per split, the best over the
steps of an ascent (`CrownNet.nodeBound`). A node is verified when some row's bound exceeds the
margin; else the neuron of the largest loss of its upper line is split, and the bound of a parent
holds on its children. The open nodes are a stack of batches, the last batch's children first. The
slopes and multipliers are the steps' or a guide's (`CrownNet.guidedBound`).

## Inputs
* `F` – the recorded chain, its activations ReLUs
* `A` – the rows
* `b` – their offsets
* `x` – the box's center
* `r` – the box's radius
* `o` – the options
* `check` – the check of candidate counterexamples
* `guide` – where the slopes and multipliers come from, `none` for the steps
* `next` – the neurons split next, `none` for the score's

## Output
* the verdict, with what CORA.cpp counts and the bounds of the nodes in the order of the run
-/

-- Authors:       Claude Opus 5.6, Claude Sonnet 5.6
-- Written:       21-December-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n k K : ℕ} {C : Type}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The corners where the rows' last bounds are attained. -/
@[step_of CrownNet.crownBab]
def CrownBab.Node.step_corners (N : CrownBab.Node 𝕋 n K) : List (Vector 𝕋 n) :=
  (List.finRange K).map fun i => (N.rows.get i).corner

/-- The largest of a node's bounds. -/
@[step_of CrownNet.crownBab]
def CrownBab.Node.step_low (N : CrownBab.Node 𝕋 n K) : 𝕋 :=
  match (List.finRange K).map N.best.get with
  | [] => zero
  | a :: l => l.foldl maximum a

/-- The neurons that cross zero, by layer: the layer, the neuron and the nearer bound. -/
@[step_of CrownNet.crownBab]
def CrownNet.step_crossing {n k : ℕ} : CrownNet 𝕋 n k → ℕ → List (ℕ × ℕ × 𝕋)
  | .nil, _ => []
  | .linear _ _ rest, j => rest.step_crossing j
  | .split _ rest, j => rest.step_crossing j
  | .act p l u _ _ _ _ rest, j =>
    ((List.finRange _).filterMap fun i =>
      if !p i && ltStrict (l i) zero && ltStrict zero (u i) then
        some (j, i.val, minimum (neg (l i)) (u i)) else none) ++ rest.step_crossing (j + 1)

/-- The node with the neuron to split next: of those not split the first with the largest loss of
its upper line in the best row, or, where none is above zero, the widest. -/
@[step_of CrownNet.crownBab]
def CrownNet.step_choose (F : CrownNet 𝕋 n k) (N : CrownBab.Node 𝕋 n K) : CrownBab.Node 𝕋 n K :=
  let first {β : Type} (g : β → 𝕋) (l : List β) : Option β := l.foldl (fun m a => match m with
    | none => some a
    | some c => if ltStrict (g c) (g a) then some a else some c) none
  -- the best row, and what its upper lines lose
  let losses : List (Array 𝕋) := match first (fun i => N.best.get i) (List.finRange K) with
    | some i => (N.rows.get i).layers.map fun L => L.2.2
    | none => []
  let loss (c : ℕ × ℕ × 𝕋) : 𝕋 := (losses.getD c.1 #[]).getD c.2.1 zero
  let free := (F.step_crossing 0).filter fun c => (N.signs.getD c.1 #[]).getD c.2.1 0 = 0
  let pick := match first loss free with
    | some c => if ltStrict zero (loss c) then some c else first (·.2.2) free
    | none => none
  { N with next := pick.map fun c => (c.1, c.2.1) }

/-- The node number `m` with the neuron to split next, by the score or as `next` says. -/
@[step_of CrownNet.crownBab]
def CrownNet.step_next (F : CrownNet 𝕋 n k) (next : Option CrownBab.Branching) (m : ℕ)
    (N : CrownBab.Node 𝕋 n K) : CrownBab.Node 𝕋 n K :=
  match next with
  | none => F.step_choose N
  | some f => { N with next := f m }

/-- The child of a node on the side `s` of its neuron, at the best slopes and multipliers. -/
@[step_of CrownNet.crownBab]
def CrownBab.Node.step_child (s : SignType) (N : CrownBab.Node 𝕋 n K) : CrownBab.Node 𝕋 n K :=
  match N.next with
  | some (j, i) => { N with signs := N.signs.modify j fun a => a.setIfInBounds i s }
  | none => N

/-- The search over the stack of batches of open nodes, with what it counts so far. -/
@[step_of CrownNet.crownBab]
def CrownNet.step_search (F : CrownNet 𝕋 n k) (A : Mat 𝕋 K k) (b : Vec 𝕋 K) (x r : Vec 𝕋 n)
    (o : CrownBab.Options 𝕋) (check : List (Vector 𝕋 n) → Option C)
    (guide : Option (CrownBab.Guide 𝕋)) (next : Option CrownBab.Branching) :
    ℕ → List (List (CrownBab.Node 𝕋 n K)) → ℕ → ℕ → Option 𝕋 → List (List 𝕋) →
      CrownBab.Verdict C × ℕ × ℕ × Option 𝕋 × List (List 𝕋)
  | _, [], nodes, closed, margin, seen => (.verified, nodes, closed, margin, seen)
  | 0, _ :: _, nodes, closed, margin, seen => (.unknown, nodes, closed, margin, seen)
  | fuel + 1, top :: stack, nodes, closed, margin, seen =>
    -- 1. half a batch of parents, the last ones of the last batch
    let keep := top.length - max 1 (o.batch / 2)
    let parents := top.drop keep
    let stack := if keep = 0 then stack else top.take keep :: stack
    if parents.any (·.next.isNone) then (.unknown, nodes, closed, margin, seen) else
    -- 2. their children, bounded; a parent's bounds hold on them
    let children := (F.guidedBound A b x r o o.steps guide (nodes + 1)
        (parents.map (·.step_child 1) ++ parents.map (·.step_child (-1)))).map fun N =>
      { N with best := Vector.ofFn fun i => maximum (N.rows.get i).best (N.best.get i) }
    let opens := (children.zipIdx.filter fun N => !N.1.closed o.margin).map fun (N, j) =>
      F.step_next next (nodes + 1 + j) N
    let nodes := nodes + children.length
    let closed := closed + (children.length - opens.length)
    let seen := seen ++ children.map (·.best.toList)
    if opens.isEmpty then
      F.step_search A b x r o check guide next fuel stack nodes closed margin seen else
    -- 3. the corners of the weakest open nodes
    let sorted := opens.mergeSort fun M N => le M.step_low N.step_low
    let margin := sorted.head?.map (·.step_low)
    match if o.witnesses = 0 then none else
        check ((sorted.take o.witnesses).flatMap CrownBab.Node.step_corners) with
    | some c => (.falsified c, nodes, closed, margin, seen)
    | none =>
      -- 4. the open nodes on the stack
      if o.frontier < ((opens :: stack).map List.length).sum then
        (.unknown, nodes, closed, margin, seen) else
      F.step_search A b x r o check guide next fuel (opens :: stack) nodes closed margin seen


-- =====================================  MAIN DEFINITION  ====================================== --

def CrownNet.crownBab (F : CrownNet 𝕋 n k) (A : Mat 𝕋 K k) (b : Vec 𝕋 K) (x r : Vec 𝕋 n)
    (o : CrownBab.Options 𝕋) (check : List (Vector 𝕋 n) → Option C)
    (guide : Option (CrownBab.Guide 𝕋) := none) (next : Option CrownBab.Branching := none) :
    CrownBab.Result 𝕋 C K :=
  -- 1. the root: no split, CROWN's slopes, no multipliers
  let start : CrownBab.Node 𝕋 n K := F.rootNode x
  let roots := (F.guidedBound A b x r o o.rootSteps guide 0 [start]).map CrownBab.Node.own
  let best := ((roots.head?).getD start).best
  -- 2. a row's bound that decides, or a corner that is a counterexample
  if roots.all (·.closed o.margin) then ⟨.verified, best, 0, 0, none, []⟩ else
  match check (roots.flatMap CrownBab.Node.step_corners) with
  | some c => ⟨.falsified c, best, 0, 0, none, []⟩
  | none =>
    -- 3. the search below the root
    let (verdict, nodes, verified, openMargin, seen) := F.step_search A b x r o check guide next
      o.batches [roots.map (F.step_next next 0)] 0 0 none []
    ⟨verdict, best, nodes, verified, openMargin, seen⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
