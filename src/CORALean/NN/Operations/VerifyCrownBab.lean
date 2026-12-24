module

public import CORALean.NN.Operations.CrownNetAffineBab
public import CORALean.NN.Operations.CrownNetCrownBab
public import CORALean.NN.Operations.CrownNetEnclose
public import CORALean.NN.Operations.CrownNetFreeze
public import CORALean.NN.Operations.CrownNetLayerBounds
public import CORALean.NN.Operations.CrownNetTighten
public import CORALean.NN.Operations.ReluLayerRecord
public import CORALean.NN.Operations.SetBasedNetCenterBox
public import CORALean.NN.Operations.SetBasedNetCheckPoints
public import CORALean.NN.Operations.SetBasedNetCrossingSlots
public import CORALean.NN.Operations.SetBasedNetExcluded
public import CORALean.NN.Operations.SetBasedNetOuterCenter
public import CORALean.NN.Operations.SetBasedNetRowLowerBounds
public import CORALean.NN.Operations.ZonotopeOfRadii

@[expose] public section

/-!
# Verification of a ReLU chain by splits of its ReLUs

CORA.cpp's verify at `refinement_method` `"crown-bab"` (`aux_crown_bab`): per box the zonotope with
a generator per crossing neuron's error, CROWN's bounds of the layers' inputs, and the zonotope
again at them. A polytope that no row of it excludes is open; the open ones' rows are bounded at the
root together, and each polytope still open gets its own branch and bound (`CrownNet.crownBab`), the
weakest first. The run ends at the first that is not verified.

## Inputs
* `n` – the inputs
* `L` – the layers
* `gens` – the input dimensions with a generator
* `Φ` – the network over floats, for the counterexamples
* `round32` – the roundings to binary32
* `lo` – the lower ends of the boxes, one per case
* `hi` – their upper ends
* `A` – rows of the unsafe polytopes, `K p` of polytope `p`
* `b` – offsets of the rows
* `pc` – the case of each polytope
* `o` – the options
* `guides` – where the numbers and the neurons split next come from

## Output
* the verdict, and the counts with the bounds in the order of the run
-/

-- Authors:       Claude Opus 5.6, Claude Sonnet 5.6
-- Written:       21-December-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {P : ℕ} {K : Fin P → ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The runs of `f` one after the other until one is not verified, with the sums of the counts and
the bounds in this order. -/
@[step_of SetBasedNet.verifyCrownBab]
def CrownBab.step_all {α C : Type} (f : α → CrownBab.Verdict C × CrownBab.Counts 𝕋) :
    List α → CrownBab.Verdict C × CrownBab.Counts 𝕋
  | [] => (.verified, ⟨0, 0, 0, none, 0, 0, [], []⟩)
  | a :: l =>
    match f a with
    | (.verified, s) =>
      let (v, t) := CrownBab.step_all f l
      (v, ⟨s.opened + t.opened, s.nodes + t.nodes, s.verified + t.verified,
        SetBasedNet.least (s.root.toList ++ t.root.toList),
        s.affineVerified + t.affineVerified, s.affineNodes + t.affineNodes,
        s.searches ++ t.searches, s.boxes ++ t.boxes⟩)
    | r => r

/-- The polytopes of `opens` that no row's bound at the root of the search excludes, all rows
bounded at once, and these rows' bounds. -/
@[step_of SetBasedNet.verifyCrownBab]
def CrownNet.step_roots {n k : ℕ} (F : CrownNet 𝕋 n k) (A : (p : Fin P) → Mat 𝕋 (K p) k)
    (b : (p : Fin P) → Vec 𝕋 (K p))
    (o : CrownBab.Options 𝕋) (x r : Vec 𝕋 n) (opens : List (Fin P))
    (guide : Option (CrownBab.Guide 𝕋)) : List (Fin P) × List 𝕋 :=
  let rows := opens.flatMap fun p => (List.finRange (K p)).map fun i =>
    (⟨p, i⟩ : (p : Fin P) × Fin (K p))
  let nodes := F.guidedBound (fun j : Fin rows.length => A rows[j].1 rows[j].2)
    (fun j => b rows[j].1 rows[j].2) x r o o.rootSteps guide 0 [F.rootNode x]
  (opens.filter fun p => !nodes.any fun N => (List.finRange rows.length).any fun j =>
      rows[j].1 = p && ltStrict o.margin (N.rows.get j).best,
    nodes.flatMap fun N => (List.finRange rows.length).map fun j => (N.rows.get j).best)

/-- The root of the box `(x, r)` of case `c`: the recorded chain at its bounds, the number of the
polytopes its zonotope leaves open, those that their rows' roots leave open too, the bounds of
these roots, and the bounds of the layers' inputs of the recorded chain. -/
@[step_of SetBasedNet.verifyCrownBab]
def CrownBab.step_root (n : ℕ) (L : List (ReluLayer 𝕋)) (gens : List (Fin n))
    (slots : List (GraphSlots 𝕋))
    (A : (p : Fin P) → Mat 𝕋 (K p) (ReluLayer.outDim n L))
    (b : (p : Fin P) → Vec 𝕋 (K p)) (pc : Fin P → ℕ)
    (o : CrownBab.VerifyOptions 𝕋) (guides : CrownBab.Guides 𝕋) (x r : Vector 𝕋 n) (c : ℕ) :
    CrownNet 𝕋 n (ReluLayer.outDim n L) × ℕ × List (Fin P) × Option (List ℕ × List 𝕋) ×
      List (Array 𝕋 × Array 𝕋) :=
  let x₀ : Vec 𝕋 n := fun j => x.get j
  let r₀ : Vec 𝕋 n := fun j => r.get j
  -- 1. the bounds of the layers' inputs, the zonotope's cut by CROWN's
  let Z := Zonotope.ofRadii gens x r
  let F₀ := ReluLayer.record n L slots Z
  let F := if o.bounds then
    F₀.tighten x₀ r₀ o.toAdamOptions o.boundSteps o.boundStep o.windows else F₀
  -- 2. the polytopes that the zonotope at these bounds leaves open, the weakest first
  let Y := F.enclose slots Z
  let lower : Vector (Array 𝕋) P := Vector.ofFn fun p =>
    SetBasedNet.rowLowerBounds (fun _ : Fin 1 => A p) (fun _ => b p) Y
  let excluded (p : Fin P) : Bool :=
    (SetBasedNet.excluded (K p) o.margin (fun _ : Fin 1 => pc p) (lower.get p) c).getD 0 true
  let best (p : Fin P) : 𝕋 := (SetBasedNet.largest ((List.finRange (K p)).map fun i =>
    (lower.get p).getD i.val zero)).getD zero
  let opens := ((List.finRange P).filter fun p => !excluded p).mergeSort fun p q =>
    le (best p) (best q)
  -- 3. all their rows at the root of the search
  let together := if 1 < opens.length then
    some (F.step_roots A b o.toOptions x₀ r₀ opens (guides.roots c)) else none
  (F, opens.length, (together.map (·.1)).getD opens,
    together.map fun t => (opens.map (·.val), t.2), F₀.layerBounds)

/-- The slopes of a row's affine forms: the best of the root's ascent, all its steps taken, and the
chord's, `-1`, where the row's upper line is read. -/
@[step_of SetBasedNet.verifyCrownBab]
def CrownNet.step_affineSlopes {n k : ℕ} (F : CrownNet 𝕋 n k) (Λ : Vec 𝕋 k) (d : 𝕋) (x r : Vec 𝕋 n)
    (o : CrownBab.Options 𝕋) : List (Array 𝕋) :=
  (F.nodeBound (K := 1) (fun _ => Λ) (fun _ => d) x r o o.rootSteps [F.rootNode x] false).flatMap
    fun N => let R := N.rows.get 0
      List.zipWith (fun α (layer : Array 𝕋 × Array 𝕋 × Array 𝕋) => α.mapIdx fun i a =>
        if ltStrict zero (layer.2.2.getD i zero) then neg one else a) R.α R.layers

/-- The search of the open polytope number `p`: of one row first on the affine forms, then with
CROWN's bound. -/
@[step_of SetBasedNet.verifyCrownBab]
def CrownNet.step_polytope {n k K : ℕ} {C : Type} (p : ℕ) (F : CrownNet 𝕋 n k) (A : Mat 𝕋 K k)
    (b : Vec 𝕋 K)
    (x r : Vec 𝕋 n) (o : CrownBab.VerifyOptions 𝕋) (check : List (Vector 𝕋 n) → Option C)
    (guide : Option (CrownBab.Guide 𝕋)) (affine : Option (AffineGuide 𝕋))
    (next : Option CrownBab.Branching) :
    CrownBab.Verdict C × CrownBab.Counts 𝕋 :=
  let (done, nodes, affineBounds) := match o.affine, List.finRange K with
    | some ao, [i] =>
      let α := if ao.chord then [] else F.step_affineSlopes (A i) (b i) x r o.toOptions
      let run := F.affineBab α (A i) (b i) x r o.margin ao affine
      (run.1, run.2.1, some run.2.2)
    | _, _ => (false, 0, none)
  if done then (.verified, ⟨0, 0, 0, none, 1, nodes, [⟨p, affineBounds, none⟩], []⟩) else
    let run := F.crownBab A b x r o.toOptions check guide next
    let root := (List.finRange K).map run.root.get
    (run.verdict, ⟨0, run.nodes, run.verified, SetBasedNet.largest root, 0, nodes,
      [⟨p, affineBounds, some (root, run.bounds)⟩], []⟩)


-- =====================================  MAIN DEFINITION  ====================================== --

def SetBasedNet.verifyCrownBab (n : ℕ) (L : List (ReluLayer 𝕋)) (gens : List (Fin n))
    (Φ : Vec 𝕋 n → Vec 𝕋 (ReluLayer.outDim n L)) (round32 : SetBasedNet.Round32 𝕋)
    (lo hi : List (Vec 𝕋 n))
    (A : (p : Fin P) → Mat 𝕋 (K p) (ReluLayer.outDim n L))
    (b : (p : Fin P) → Vec 𝕋 (K p)) (pc : Fin P → ℕ)
    (o : CrownBab.VerifyOptions 𝕋) (guides : CrownBab.Guides 𝕋 := {}) :
    CrownBab.Verdict (Vec 𝕋 n × Vec 𝕋 (ReluLayer.outDim n L)) × CrownBab.Counts 𝕋 :=
  -- 1. the boxes as centers and radii, and the slots of the first one
  let boxes := (lo.zip hi).zipIdx.map fun ((l, u), c) =>
    (SetBasedNet.outerCenter round32 l u, c)
  let slots := match boxes with
    | [] => []
    | (B, _) :: _ => SetBasedNet.crossingSlots n L (Zonotope.ofRadii gens B.1 B.2)
  -- 2. box by box
  CrownBab.step_all (fun ((x, r), c) =>
    let check pts := SetBasedNet.checkPoints Φ round32 lo hi A b pc o.maxCandidates
      (pts.map fun p => (p, c))
    let (F, opened, opens, roots, record) := CrownBab.step_root n L gens slots A b pc o guides x r c
    let (verdict, counts) := CrownBab.step_all (fun p =>
      F.step_polytope p.val (A p) (b p) (fun j => x.get j) (fun j => r.get j) o check
        (guides.search c p.val) (guides.affine c p.val) (guides.branching c p.val)) opens
    (verdict, { counts with
      opened := opened, searches := [],
      boxes := [⟨c, record, F.layerBounds,
        fun _ => (F.freeze slots (Zonotope.ofRadii gens x r)).net.layerBounds, roots,
        counts.searches⟩] })) boxes

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
