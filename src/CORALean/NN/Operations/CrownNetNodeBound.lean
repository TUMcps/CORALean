module

public import CORALean.NN.Operations.Basic
public import CORALean.NN.Operations.CrownNetWithNode
public import CORALean.NN.Operations.CrownNetSweep
public import CORALean.NN.Operations.SetBasedNetAdamSlopes
public import CORALean.NN.Operations.CrownBackwardBoundFloat
public import CORALean.NN.Layers.Operations.ClampUnit
public import CORALean.Global.StepOf

@[expose] public section

/-!
# The bounds of a batch of nodes of ReLU splits

CORA.cpp's `CrownBab::bound`: per node and row CROWN's backward bound at the node's splits, slopes
and multipliers (`CrownNet.withNode`), the best over the steps of a projected Adam on both, from the
slopes and multipliers that the node comes with. The steps end when every node of the batch has a
row above the margin. Every step's bound holds.

## Inputs
* `F` – the chain
* `A` – the rows
* `b` – their offsets
* `x` – the box's center
* `r` – the box's radius
* `o` – the options
* `steps` – the number of steps
* `nodes` – the nodes
* `stop` – whether to stop once every node has a row above the margin

## Output
* the nodes with their rows' bounds, slopes and multipliers
-/

-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n k K : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- One pass at the slopes and multipliers of the ascent: the row's bound less its offset, kept with
them where it is better than `best` (`none`: the first pass). -/
@[step_of CrownNet.nodeBound]
def CrownNet.step_pass (F : CrownNet 𝕋 n k) (σ : List (Array SignType)) (Λ : Vec 𝕋 k) (d : 𝕋)
    (x r : Vec 𝕋 n) (first : Bool) (R : CrownBab.Row 𝕋 n) : CrownBab.Row 𝕋 n :=
  let α := R.αs.map (·.1)
  let β := R.βs.map (·.1)
  let G := F.withNode σ α β
  let value := subDown (G.backwardBound Λ x r) d
  let (corner, layers) := G.sweep Λ x r
  if first || ltStrict R.best value then ⟨value, α, β, corner, layers, R.αs, R.βs⟩ else
    { R with corner := corner, layers := layers }

/-- Adam's step `t` on a row's slopes, onto `[0, 1]`, and on its multipliers, onto `[0, ∞)`; a
multiplier's derivative is its neuron's input times the sign. -/
@[step_of CrownNet.nodeBound]
def CrownBab.Row.step_ascend (o : CrownBab.Options 𝕋) (σ : List (Array SignType)) (t : ℕ)
    (R : CrownBab.Row 𝕋 n) : CrownBab.Row 𝕋 n :=
  let signed (s : Array SignType) (g : Array 𝕋) : Array 𝕋 := g.mapIdx fun i v =>
    if s.getD i 0 = 1 then v else if s.getD i 0 = -1 then neg v else zero
  { R with
    αs := SetBasedNet.adamSlopes o.toAdamOptions o.alphaStep clampUnit t R.αs (R.layers.map (·.1))
    βs := SetBasedNet.adamSlopes o.toAdamOptions o.betaStep (maximum · zero) t R.βs
      (List.zipWith signed σ (R.layers.map fun L => L.2.1)) }


-- =====================================  MAIN DEFINITION  ====================================== --

def CrownNet.nodeBound (F : CrownNet 𝕋 n k) (A : Mat 𝕋 K k) (b : Vec 𝕋 K) (x r : Vec 𝕋 n)
    (o : CrownBab.Options 𝕋) (steps : ℕ) (nodes : List (CrownBab.Node 𝕋 n K))
    (stop : Bool := true) :
    List (CrownBab.Node 𝕋 n K) :=
  let pass (first : Bool) (prepare : List (Array SignType) → CrownBab.Row 𝕋 n → CrownBab.Row 𝕋 n)
      (N : CrownBab.Node 𝕋 n K) : CrownBab.Node 𝕋 n K :=
    { N with rows := Vector.ofFn fun i =>
        F.step_pass N.signs (A i) (b i) x r first (prepare N.signs (N.rows.get i)) }
  -- 1. the first pass, Adam without means
  let start := nodes.map (pass true fun _ R =>
    { R with αs := R.α.map fun a => (a, #[], #[]), βs := R.β.map fun a => (a, #[], #[]) })
  -- 2. the steps, each with its pass
  (List.range steps).foldl (fun nodes t =>
    if stop && nodes.all fun N => N.own.closed o.margin then nodes else
      nodes.map (pass false fun σ R => R.step_ascend o σ t)) start

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
