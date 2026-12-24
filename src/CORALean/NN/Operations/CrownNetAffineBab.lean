module

public import CORALean.NN.Definitions.CrownBabGuide
public import CORALean.NN.Operations.CrownNetAffineForms
public import CORALean.Global.Float.Sqrt

@[expose] public section

/-!
# The branch and bound on the affine forms of a chain

CORA.cpp's `priv_affine_bab`: a node fixes the first crossing neurons of one order to a side. There
the row's own coefficient of a split neuron's factor is replaced by the neuron's form, the side and
the neuron's bound on it get multipliers, and the least value of the Lagrangian on the factors' box
bounds the row. The order and the multipliers are free: they decide how tight the bound is, not
whether it holds. So the multipliers are those of Polyak's steps, or a guide's: CORA.cpp's
`affine_bab_search` takes the steps in float32 and evaluates the nodes that these close once more.

## Inputs
* `F` – the chain at its bounds
* `α` – the slopes per ReLU layer, the chord's where one is negative or missing
* `Λ` – the row on the outputs
* `b` – its offset
* `x` – the box's center
* `r` – its radius
* `margin` – a node is closed when its bound exceeds it
* `o` – the options of the search
* `guide` – where the multipliers come from, `none` for the steps

## Output
* whether the row exceeds the margin on the whole box, the number of nodes bounded, the row's
  bound on the whole box and, per node in the order of the run, what it is compared by
-/

-- Authors:       Claude Opus 5.6, Claude Sonnet 5.6
-- Written:       21-December-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n k : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The neuron `j` as a split of the row `d`: inactive, its factor is `-1 - (s / h) z`, active
`((1 - s) z - h) / h`, with `z` its form. -/
@[step_of CrownNet.affineBab]
def AffineSplit.step_of {N : ℕ} (n : ℕ) (d : Vector (Bracket 𝕋) N) (ν : AffineNeuron 𝕋 N) (j : ℕ) :
    AffineSplit 𝕋 N :=
  let own := d[n + j]?.getD (Bracket.point zero)
  let ratio := (Bracket.point ν.slope).div ν.half
  let rest := (Bracket.point one - Bracket.point ν.slope).div ν.half
  -- the coefficient of the form, and the shift of the constant, per side
  let rOff := -(ratio * own)
  let sOff := -((Bracket.point one + ratio * ν.center) * own)
  let rOn := rest * own
  let sOn := (rest * ν.center - Bracket.point one) * own
  { ν with
    own := n + j
    ratio := fun off => if off then rOff else rOn
    shift := fun off => if off then sOff else sOn }

/-- A step that does not decrease `c η - ‖r + η d‖₁`, by bisections of its derivative's sign between
the breakpoints, and whether it still grows past the last of them (only an ordering reads it). -/
@[step_of CrownNet.affineBab]
def AffineSplit.step_lineSearch {N : ℕ} (o : AffineOptions 𝕋) (r d : Vector 𝕋 N) (c : 𝕋) :
    𝕋 × Bool :=
  let w := d.map absolute
  let t : Vector 𝕋 N := Vector.ofFn fun g =>
    if ltStrict zero (w.get g) then
      (if ltStrict zero (d.get g) then divUp (neg (r.get g)) (d.get g)
        else divUp (r.get g) (neg (d.get g))) else zero
  let top := addUp c (sumUp w.get)
  let rises (η : 𝕋) : Bool :=
    let s := sumUp fun g => if ltStrict (t.get g) η then w.get g else zero
    ltStrict zero (subUp top (addUp s s))
  -- the breakpoints above zero
  let cross := t.toList.filter (ltStrict zero ·)
  let stop := cross.foldl maximum zero
  let start := cross.foldl minimum stop
  let grows := rises (half start)
  let beyond := rises (addUp (addUp stop stop) o.tiny)
  let ends := (List.range o.bisections).foldl (fun (lo, hi) _ =>
    let mid := sqrtUp 64 (mulUp lo hi)
    if rises mid then (mid, hi) else (lo, mid)) (start, stop)
  (if grows then (if beyond then stop else ends.1) else zero, grows && beyond)

/-- The bound of the row with one neuron split, on its worse side: the order of the splits, `none`
where neither side is reached. -/
@[step_of CrownNet.affineBab]
def AffineSplit.step_score {N : ℕ} (o : AffineOptions 𝕋) (d : Vector (Bracket 𝕋) N) (c₀ : 𝕋)
    (S : AffineSplit 𝕋 N) : Option 𝕋 :=
  let side (off : Bool) : Option 𝕋 :=
    let ratio := (S.ratio off).lo
    let r : Vector 𝕋 N := Vector.ofFn fun g => addUp
      (if g.val = S.own then zero else (d.get g).lo) (mulUp (S.coef.get g).lo ratio)
    let dir := if off then S.coef.map (·.lo) else S.coef.map fun a => neg a.lo
    let dc := if off then S.center.lo else neg S.center.lo
    let (η, unbounded) := AffineSplit.step_lineSearch o r dir dc
    let norm := sumUp fun g => absolute (addUp (r.get g) (mulUp (dir.get g) η))
    if unbounded then none else
      some (addUp (subUp (addUp (S.shift off).lo (mulUp η dc)) norm) c₀)
  match side true, side false with
  | some a, some b => some (minimum a b)
  | some a, none => some a
  | none, b => b

/-- What a node knows of a split: the constraint `σ z ≤ 0` of the side and the neuron's bound there
at the factors zero, and the 1-norm of the neuron's form. -/
@[step_of CrownNet.affineBab]
def AffineSide.step_rows {N : ℕ} (S : AffineSide 𝕋 N) : Bracket 𝕋 × Bracket 𝕋 × Bracket 𝕋 :=
  (if S.off then S.split.center else -S.split.center,
    if S.off then Bracket.point S.split.l - S.split.center
      else S.split.center - Bracket.point S.split.u,
    Bracket.sum fun g => (S.split.coef.get g).abs)

/-- A lower bound of the row on a node at its multipliers, those below zero read as zero: the least
value of the Lagrangian on the box of the factors, whose coefficients come with it. -/
@[step_of CrownNet.affineBab]
def CrownNet.step_value {N : ℕ} (o : AffineOptions 𝕋) (d : Vector (Bracket 𝕋) N)
    (c₀ : Bracket 𝕋) (S : Array (AffineSide 𝕋 N))
    (rows : Array (Bracket 𝕋 × Bracket 𝕋 × Bracket 𝕋)) :
    𝕋 × Vector (Bracket 𝕋) N :=
  let row (j : Fin S.size) := rows[j.val]?.getD S[j].step_rows
  let p (j : Fin S.size) := Bracket.point (maximum S[j].p zero)
  let q (j : Fin S.size) := Bracket.point (maximum S[j].q zero)
  let ratio (j : Fin S.size) := S[j].split.ratio S[j].off
  let shift (j : Fin S.size) := S[j].split.shift S[j].off
  -- 1. the row with the split neurons' factors replaced, and the multipliers' part
  let mult := Vector.ofFn fun j : Fin S.size =>
    if S[j].off then p j - q j else -(p j - q j)
  let r : Vector (Bracket 𝕋) N := Vector.ofFn fun g =>
    ((if S.any (·.split.own = g.val) then Bracket.point zero else d.get g) +
      Bracket.sum fun j => ratio j * S[j].split.coef.get g) +
      Bracket.sum fun j => mult.get j * S[j].split.coef.get g
  -- 2. the Lagrangian's least value
  let c := Bracket.sum shift + c₀
  let v := c + (Bracket.sum fun j => p j * (row j).1 + q j * (row j).2.1) -
    Bracket.sum fun g => (r.get g).abs
  -- 3. less CORA.cpp's allowance for the rounding of its sums
  let sizes := (Bracket.sum fun j => (shift j).abs + (ratio j).abs * (row j).2.2) +
    (c₀.abs + Bracket.sum fun g => (d.get g).abs)
  let terms := sizes + Bracket.sum fun j => p j * ((row j).1.abs + (row j).2.2) +
    q j * ((row j).2.1.abs + (row j).2.2)
  let ulps := nsmulUp (2 * (N + S.size + 16)) o.eps
  (subDown v.lo (maximum (mulUp terms.hi ulps) zero), r)

/-- Polyak's step toward the target along the supergradient at a node's minimizer. -/
@[step_of CrownNet.affineBab]
def CrownNet.step_ascend {N : ℕ} (o : AffineOptions 𝕋) (S : Array (AffineSide 𝕋 N))
    (rows : Array (Bracket 𝕋 × Bracket 𝕋 × Bracket 𝕋)) (value : 𝕋) (r : Vector (Bracket 𝕋) N) :
    Array (AffineSide 𝕋 N) :=
  let corner : Vector 𝕋 N := r.map fun a => if ltStrict a.lo zero then one else neg one
  -- 1. the constraints there, a multiplier at zero not below it
  let held (p g : 𝕋) := if le p zero && ltStrict g zero then zero else g
  let g := S.mapIdx fun j s =>
    let (b₀, b₁, _) := rows[j]?.getD s.step_rows
    let z := sumUp fun g => mulUp (corner.get g) (s.split.coef.get g).lo
    let z := if s.off then z else neg z
    (held s.p (addUp b₀.lo z), held s.q (subUp b₁.lo z))
  -- 2. the step
  let norm := sumUp fun j : Fin g.size => addUp (mulUp g[j].1 g[j].1) (mulUp g[j].2 g[j].2)
  let η := if ltStrict zero norm then
    divUp (maximum (subUp o.target value) zero) (maximum norm o.tiny) else zero
  S.mapIdx fun j s =>
    let (g₀, g₁) := g[j]?.getD (zero, zero)
    { s with
      p := maximum (addUp s.p (mulUp g₀ η)) zero
      q := maximum (addUp s.q (mulUp g₁ η)) zero }

/-- The best bound of the steps, with its multipliers. -/
@[step_of CrownNet.affineBab]
def CrownNet.step_ascent {N : ℕ} (o : AffineOptions 𝕋) (d : Vector (Bracket 𝕋) N) (c₀ : Bracket 𝕋)
    (rows : Array (Bracket 𝕋 × Bracket 𝕋 × Bracket 𝕋)) : ℕ → Array (AffineSide 𝕋 N) →
    Option (𝕋 × Array (AffineSide 𝕋 N)) → 𝕋 × Array (AffineSide 𝕋 N)
  | steps, S, top =>
    let (value, r) := CrownNet.step_value o d c₀ S rows
    let top := match top with
      | some t => if ltStrict t.1 value then (value, S) else t
      | none => (value, S)
    match steps with
    | 0 => top
    | steps + 1 =>
      CrownNet.step_ascent o d c₀ rows steps (CrownNet.step_ascend o S rows value r) (some top)

/-- A node: whether its bound is above the margin or a side of it is empty, its best
multipliers, and both numbers. -/
@[step_of CrownNet.affineBab]
def CrownNet.step_node {N : ℕ} (o : AffineOptions 𝕋) (d : Vector (Bracket 𝕋) N) (c₀ : Bracket 𝕋)
    (margin : 𝕋) (S : Array (AffineSide 𝕋 N)) :
    Bool × Array (AffineSide 𝕋 N) × AffineValue 𝕋 :=
  let rows := S.map AffineSide.step_rows
  let slack := maximum o.emptySide zero
  let empty := rows.any fun (b₀, b₁, a) =>
    ltStrict (addUp a.hi slack) b₀.lo || ltStrict (addUp a.hi slack) b₁.lo
  let (value, S) := CrownNet.step_ascent o d c₀ rows o.polyak S none
  (empty || ltStrict margin value, S, ⟨empty, [value]⟩)

/-- A node at the guide's numbers: whether it is evaluated and its bound there, or at no
multipliers, is above the margin, or a side of it is empty. -/
@[step_of CrownNet.affineBab]
def CrownNet.step_guided {N : ℕ} (o : AffineOptions 𝕋) (d : Vector (Bracket 𝕋) N) (c₀ : Bracket 𝕋)
    (margin : 𝕋) (g : Bool × Array (𝕋 × 𝕋)) (S : Array (AffineSide 𝕋 N)) :
    Bool × Array (AffineSide 𝕋 N) × AffineValue 𝕋 :=
  let at' (p : ℕ → 𝕋 × 𝕋) : Array (AffineSide 𝕋 N) := S.mapIdx fun j s =>
    { s with p := maximum (p j).1 zero, q := maximum (p j).2 zero }
  let T := at' fun j => g.2.getD j (zero, zero)
  if g.1 then
    let at_p := CrownNet.step_node { o with polyak := 0 } d c₀ margin T
    let at_zero := CrownNet.step_node { o with polyak := 0 } d c₀ margin (at' fun _ => (zero, zero))
    (at_p.1 || at_zero.1, T,
      ⟨at_p.2.2.empty || at_zero.2.2.empty, at_p.2.2.values ++ at_zero.2.2.values⟩)
  else (false, T, ⟨false, []⟩)

/-- A batch of nodes, the first of them number `first`, by the steps or at the guide's numbers. -/
@[step_of CrownNet.affineBab]
def CrownNet.step_bounded {N : ℕ} (o : AffineOptions 𝕋) (d : Vector (Bracket 𝕋) N) (c₀ : Bracket 𝕋)
    (margin : 𝕋) (guide : Option (AffineGuide 𝕋)) (first : ℕ)
    (batch : List (Array (AffineSide 𝕋 N))) :
    List (Bool × Array (AffineSide 𝕋 N) × AffineValue 𝕋) :=
  match guide with
  | none => batch.map (CrownNet.step_node o d c₀ margin)
  | some g => batch.zipIdx.map fun (S, j) =>
    CrownNet.step_guided o d c₀ margin (g (first + j)) S

/-- The search over the stack of parts of open nodes, each of one depth; `held` counts the open
nodes, `nodes` those bounded, `seen` what they are compared by. `true`: every node is above the
margin. -/
@[step_of CrownNet.affineBab]
def CrownNet.step_affineSearch {N : ℕ} (o : AffineOptions 𝕋) (d : Vector (Bracket 𝕋) N)
    (c₀ : Bracket 𝕋) (margin : 𝕋) (splits : Array (AffineSplit 𝕋 N))
    (guide : Option (AffineGuide 𝕋)) :
    ℕ → List (List (Array (AffineSide 𝕋 N))) → ℕ → ℕ → List (AffineValue 𝕋) →
      Bool × ℕ × List (AffineValue 𝕋)
  | _, [], _, nodes, seen => (true, nodes, seen)
  | 0, _ :: _, _, nodes, seen => (false, nodes, seen)
  | fuel + 1, part :: stack, held, nodes, seen =>
    -- 1. a batch, the last nodes of the last part
    let keep := part.length - max 1 o.batch
    let batch := part.drop keep
    let stack := if keep = 0 then stack else part.take keep :: stack
    -- 2. its open nodes
    let bounded := CrownNet.step_bounded o d c₀ margin guide nodes batch
    let nodes := nodes + batch.length
    let seen := seen ++ bounded.map (·.2.2)
    let opens := (bounded.filter (!·.1)).map (·.2.1)
    let held := held - batch.length
    if opens.isEmpty then
      CrownNet.step_affineSearch o d c₀ margin splits guide fuel stack held nodes seen else
    -- 3. their children: the next neuron of the order inactive, and active
    let held := held + 2 * opens.length
    let depth := (opens.headD #[]).size
    if o.frontierBytes < held * 24 * (depth + 1) || opens.any (fun S => splits.size ≤ S.size) then
      (false, nodes, seen) else
    let child (off : Bool) (S : Array (AffineSide 𝕋 N)) := match splits[S.size]? with
      | some s => S.push ⟨s, off, zero, zero⟩
      | none => S
    CrownNet.step_affineSearch o d c₀ margin splits guide fuel
      ((opens.map (child true) ++ opens.map (child false)) :: stack) held nodes seen


-- =====================================  MAIN DEFINITION  ====================================== --

def CrownNet.affineBab (F : CrownNet 𝕋 n k) (α : List (Array 𝕋)) (Λ : Vec 𝕋 k) (b : 𝕋)
    (x r : Vec 𝕋 n) (margin : 𝕋) (o : AffineOptions 𝕋)
    (guide : Option (AffineGuide 𝕋) := none) : Bool × ℕ × 𝕋 × List (AffineValue 𝕋) :=
  -- 1. the forms of the neurons and of the row, and the row's bound on the whole box
  let ⟨_, neurons, row⟩ := F.affineForms α x r Λ
  let c₀ := row.center - Bracket.point b
  let root := c₀ - Bracket.sum fun g => (row.coef.get g).abs
  if ltStrict margin root.lo then (true, 0, root.lo, []) else
  if neurons.isEmpty then (false, 0, root.lo, []) else
  -- 2. the splits in one order: the neuron whose worse side gains most first
  let splits := (neurons.zipIdx.map fun (ν, j) => AffineSplit.step_of n row.coef ν j).map
    fun S => (S, S.step_score o row.coef c₀.lo)
  let splits := (splits.mergeSort fun S T => match S.2, T.2 with
    | none, _ => true
    | some _, none => false
    | some a, some b => le b a).map (·.1)
  -- 3. the root's two children, and the search
  match splits with
  | [] => (false, 0, root.lo, [])
  | s :: _ =>
    let (verified, nodes, seen) := CrownNet.step_affineSearch o row.coef c₀ margin splits.toArray
      guide o.batches [[#[⟨s, true, zero, zero⟩], #[⟨s, false, zero, zero⟩]]] 2 0 []
    (verified, nodes, root.lo, seen)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
