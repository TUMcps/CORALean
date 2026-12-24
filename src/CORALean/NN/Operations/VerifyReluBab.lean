module

public import CORALean.NN.Definitions.ReluBabOptions
public import CORALean.NN.Operations.CrownBackwardBoundFloat
public import CORALean.NN.Operations.CrownNetFreeze
public import CORALean.NN.Operations.CrownNetLayerBounds
public import CORALean.NN.Operations.CrownNetTighten
public import CORALean.NN.Operations.CrownNetWithNode
public import CORALean.NN.Operations.FrozenNetReluBab
public import CORALean.NN.Operations.ReluLayerRecord
public import CORALean.NN.Operations.SetBasedNetCenterBox
public import CORALean.NN.Operations.SetBasedNetCrossingSlots
public import CORALean.NN.Operations.SetBasedNetExcluded
public import CORALean.NN.Operations.SetBasedNetOuterCenter
public import CORALean.NN.Operations.SetBasedNetRowLowerBounds
public import CORALean.NN.Operations.ZonotopeOfRadii

@[expose] public section

/-!
# Verification of a ReLU chain by splits of its ReLUs on a frozen zonotope

CORA.cpp's verify at `refinement_method` `"relu-bab"` (`aux_relu_bab`): per box the zonotope with
a generator per crossing neuron's error, CROWN's bounds of the layers' inputs, and the zonotope
again at them, which stays. A polytope that no row of it excludes, nor CROWN's bound of a row, is
open; each open one gets its own branch and bound over the factors (`FrozenNet.reluBab`), the
weakest first. The run ends at the first polytope that is not closed. The points that CORA.cpp
checks on the way are not part of it.

## Inputs
* `n` – the inputs
* `L` – the layers
* `gens` – the input dimensions with a generator
* `round32` – the roundings to binary32
* `lo` – the lower ends of the boxes, one per case
* `hi` – their upper ends
* `A` – rows of the unsafe polytopes, `K p` of polytope `p`
* `b` – offsets of the rows
* `pc` – the case of each polytope
* `o` – the options
* `guides` – per case and polytope the order of the splits and the multipliers

## Output
* whether every polytope is excluded, and the counts
-/

-- Authors:       Claude Opus 5.6, Claude Sonnet 5.6
-- Written:       22-December-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {P : ℕ}
  {K : Fin P → ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The runs of `f` one after the other until one is not verified, with the sums of the counts. -/
@[step_of SetBasedNet.verifyReluBab]
def ReluBab.step_all {α : Type} (f : α → Bool × ReluBab.Counts 𝕋) :
    List α → Bool × ReluBab.Counts 𝕋
  | [] => (true, ⟨0, 0, 0, [], [], []⟩)
  | a :: l =>
    let (v, s) := f a
    if v then
      let (w, t) := ReluBab.step_all f l
      (w, ⟨s.opened + t.opened, s.nodes + t.nodes, s.verified + t.verified, s.bounds ++ t.bounds,
        s.searches ++ t.searches, s.boxes ++ t.boxes⟩)
    else (v, s)

/-- The root of the box `(x, r)` of case `c`: the frozen chain, and the polytopes that neither its
zonotope nor CROWN's bound excludes, the weakest first. -/
@[step_of SetBasedNet.verifyReluBab]
def ReluBab.step_root (n : ℕ) (L : List (ReluLayer 𝕋)) (gens : List (Fin n))
    (slots : List (GraphSlots 𝕋))
    (A : (p : Fin P) → Mat 𝕋 (K p) (ReluLayer.outDim n L)) (b : (p : Fin P) → Vec 𝕋 (K p))
    (pc : Fin P → ℕ)
    (o : ReluBab.Options 𝕋) (x r : Vector 𝕋 n) (c : ℕ) :
    FrozenNet 𝕋 n (ReluLayer.outDim n L) × List (Fin P) × List (Array 𝕋 × Array 𝕋) ×
      List (Array 𝕋 × Array 𝕋) :=
  let x₀ : Vec 𝕋 n := fun j => x.get j
  let r₀ : Vec 𝕋 n := fun j => r.get j
  -- 1. the bounds of the layers' inputs, the zonotope's cut by CROWN's, and the zonotope at them
  let Z := Zonotope.ofRadii gens x r
  let F₀ := ReluLayer.record n L slots Z
  let F := if o.bounds then
    F₀.tighten x₀ r₀ o.toAdamOptions o.boundSteps o.boundStep o.windows else F₀
  let R := F.freeze slots Z
  -- 2. the polytopes that no row of the zonotope excludes, nor one's bound backwards
  let lower : Vector (Array 𝕋) P := Vector.ofFn fun p =>
    SetBasedNet.rowLowerBounds (fun _ : Fin 1 => A p) (fun _ => b p) R.set
  let excluded (p : Fin P) : Bool :=
    (SetBasedNet.excluded (K p) o.margin (fun _ : Fin 1 => pc p) (lower.get p) c).getD 0 true
  let N := R.net.withNode [] [] []
  let back (p : Fin P) : Bool := o.backward && (List.finRange (K p)).any fun i =>
    ltStrict o.margin (subDown (N.backwardBound (A p i) x₀ r₀) (b p i))
  -- 3. the weakest first
  let best (p : Fin P) : 𝕋 := (SetBasedNet.largest ((List.finRange (K p)).map fun i =>
    (lower.get p).getD i.val zero)).getD zero
  (R, ((List.finRange P).filter fun p => !excluded p && !back p).mergeSort fun p q =>
    le (best p) (best q), F₀.layerBounds, F.layerBounds)


-- =====================================  MAIN DEFINITION  ====================================== --

def SetBasedNet.verifyReluBab (n : ℕ) (L : List (ReluLayer 𝕋)) (gens : List (Fin n))
    (round32 : SetBasedNet.Round32 𝕋) (lo hi : List (Vec 𝕋 n))
    (A : (p : Fin P) → Mat 𝕋 (K p) (ReluLayer.outDim n L)) (b : (p : Fin P) → Vec 𝕋 (K p))
    (pc : Fin P → ℕ)
    (o : ReluBab.Options 𝕋) (guides : ℕ → ℕ → ReluBab.Guide 𝕋) :
    Bool × ReluBab.Counts 𝕋 :=
  -- 1. the boxes as centers and radii, and the slots of the first one
  let boxes := (lo.zip hi).zipIdx.map fun ((l, u), c) =>
    (SetBasedNet.outerCenter round32 l u, c)
  let slots := match boxes with
    | [] => []
    | (B, _) :: _ => SetBasedNet.crossingSlots n L (Zonotope.ofRadii gens B.1 B.2)
  -- 2. box by box, and there open polytope by open polytope
  ReluBab.step_all (fun ((x, r), c) =>
    let (R, opens, record, layers) := ReluBab.step_root n L gens slots A b pc o x r c
    let (v, counts) := ReluBab.step_all (fun p =>
      let run := R.reluBab (A p) (b p) o.margin o.faces (guides c p.val)
      (run.closed, ⟨0, run.nodes, run.verified, run.bounds, [(p.val, run.nodes)], []⟩)) opens
    (v, { counts with
      opened := opens.length, searches := [], boxes := [⟨c, record, layers,
        R.net.layerBounds, counts.searches⟩] }))
    boxes

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
