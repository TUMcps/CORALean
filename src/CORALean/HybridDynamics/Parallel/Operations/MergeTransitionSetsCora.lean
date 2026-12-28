module

public import CORALean.ContSet.HPolytope.Float.Operations.Intersection
public import CORALean.HybridDynamics.Operations.LinearResetLift
public import CORALean.HybridDynamics.Operations.LinearResetLiftInput
public import CORALean.HybridDynamics.Operations.LinearResetResolveCora
public import CORALean.HybridDynamics.Operations.LinearResetSynchronizeCora
public import CORALean.HybridDynamics.Parallel.Definitions.JointCora
public import CORALean.HybridDynamics.Parallel.Operations.OutputsCora

@[expose] public section

/-!
# `ParallelHybridAutomaton.mergeTransitionSetsCora`

CORA.cpp's `ParallelHybridAutomaton::merge_transition_sets` of polytope guards and linear resets
in its order (bit for bit at round-to-nearest). First every unlabeled transition jumps alone,
component by component; then every label in string order, with every component that carries it in
any location: if each has a transition of the label here, every combination (the first component
fastest) jumps together, else none. A joint jump lifts the transitions (`HPolytope.lift_`,
`LinearReset.lift`, `liftInput`; the reset's inputs are its component's first slots), intersects
the guards, sums the resets with the identity on the components that stay (`synchronizeCora`),
resolves the inputs (`resolveCora`) and numbers the target tuple, the first component fastest.

## Inputs
* `comps` – the components in their locations

## Output
* each joint transition: guard, `A`, `B` of the global inputs, `c` and target, or an error
-/

-- Authors:       Claude Opus 5.5
-- Written:       17-December-2026
-- Last update:   28-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {N : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- A transition of a component lifted to the joint state without identity, its inputs the
slots from `first` on. -/
@[step_of ParallelHybridAutomaton.mergeTransitionSetsCora]
def ParallelHybridAutomaton.step_liftCora (M first : ℕ)
    (comp : ParallelHybridAutomaton.ComponentCora 𝕋 N)
    (t : ParallelHybridAutomaton.TransitionCora 𝕋 comp.n) :
    Except String (HPolytope 𝕋 (Vec 𝕋 N) × Mat 𝕋 N N × Mat 𝕋 N M × Vec 𝕋 N) :=
  if h : first + t.m ≤ M ∧ t.m ≤ comp.binds.length then
    let guard := HPolytope.lift_ t.guard comp.stateBind
    let Ac := LinearReset.lift t.A (t.c.getD fun _ => zero) N comp.stateBind false
    let B := LinearReset.liftInput t.B N M comp.stateBind fun j => ⟨first + j.val, by omega⟩
    pure (guard, Ac.1, B, Ac.2)
  else throw s!"merge_transition_sets: a reset has {t.m} inputs, its component binds \
    {comp.binds.length}"

/-- The index of a location tuple, the first component the fastest. -/
@[step_of ParallelHybridAutomaton.mergeTransitionSetsCora]
def ParallelHybridAutomaton.step_indexCora (tuple counts : List ℕ) : ℕ :=
  (tuple.zip counts).foldr (fun (t, L) acc => t + L * acc) 0

/-- The transition of participant `(component, transition)`, lifted with the slots from the
component's offset on. -/
@[step_of ParallelHybridAutomaton.mergeTransitionSetsCora]
def ParallelHybridAutomaton.step_participantCora
    (comps : List (ParallelHybridAutomaton.ComponentCora 𝕋 N)) (M : ℕ) (offsets : List ℕ)
    (part : ℕ × ℕ) :
    Except String (HPolytope 𝕋 (Vec 𝕋 N) × Mat 𝕋 N N × Mat 𝕋 N M × Vec 𝕋 N) := do
  let (i, j) := part
  let some comp := comps[i]? | throw s!"merge_transition_sets: no component {i}"
  let some t := comp.trans[j]? | throw s!"merge_transition_sets: no transition {j} of {i}"
  ParallelHybridAutomaton.step_liftCora M (offsets.getD i 0) comp t

/-- The joint transition of the participants `(component, transition)`. -/
@[step_of ParallelHybridAutomaton.mergeTransitionSetsCora]
def ParallelHybridAutomaton.step_jointCora
    (comps : List (ParallelHybridAutomaton.ComponentCora 𝕋 N)) (parts : List (ℕ × ℕ)) :
    Except String (Σ G, ParallelHybridAutomaton.JointCora 𝕋 N G) := do
  -- the slots, the global inputs and the outputs
  let binds := comps.flatMap (·.binds)
  let M := binds.length
  let offsets := comps.scanl (fun o comp => o + comp.binds.length) 0
  let G := binds.foldl (fun g b => if b.1.isNone then max g (b.2 + 1) else g) 0
  let outputs := ParallelHybridAutomaton.outputsCora comps
  -- the lifted transitions and the target tuple
  let lifted ← parts.mapM (ParallelHybridAutomaton.step_participantCora comps M offsets)
  let tuple := comps.zipIdx.map fun (comp, i) => match parts.find? (·.1 = i) with
    | some (_, j) => (comp.trans[j]?.map (·.target)).getD comp.location
    | none => comp.location
  -- the states of the components that do not jump keep their values
  let idStates : Finset (Fin N) := Finset.univ.filter fun s => comps.zipIdx.any fun (comp, i) =>
    !(parts.any (·.1 = i)) && (List.finRange comp.n).any fun j => comp.stateBind j = s
  -- the guard, the summed reset and the resolved one
  let first :: rest := lifted | throw "synchronize needs at least one transition"
  let guard := rest.foldl (fun g l => HPolytope.intersection g l.1) first.1
  let pick := fun j : Fin lifted.length => lifted.get j
  let summed := LinearReset.synchronizeCora (fun j => (pick j).2.1) (fun j => (pick j).2.2.1)
    (fun j => some (pick j).2.2.2) idStates
  let resolved ← LinearReset.resolveCora summed.1 summed.2.1 outputs G fun s =>
    binds.getD s.val (none, 0)
  pure ⟨G, guard, resolved.1, resolved.2, summed.2.2,
    ParallelHybridAutomaton.step_indexCora tuple (comps.map (·.locations))⟩

/-- Every combination of one entry per list, the first list the fastest. -/
@[step_of ParallelHybridAutomaton.mergeTransitionSetsCora]
def ParallelHybridAutomaton.step_combinationsCora {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | p :: ps => (step_combinationsCora ps).flatMap fun rest => p.map (· :: rest)

/-- The participants of every jump, in CORA.cpp's order: the transitions without label alone,
then the labels. -/
@[step_of ParallelHybridAutomaton.mergeTransitionSetsCora]
def ParallelHybridAutomaton.step_participantsCora
    (comps : List (ParallelHybridAutomaton.ComponentCora 𝕋 N)) : List (List (ℕ × ℕ)) :=
  -- the transitions without label, each alone
  let unlabeled := comps.zipIdx.flatMap fun (comp, i) =>
    (comp.trans.zipIdx.filter (·.1.label = "")).map fun (_, j) => [(i, j)]
  -- the labels in the order of the strings, each with the components that know it
  let labels := ((comps.flatMap (·.labels)).filter (· ≠ "")).dedup.mergeSort
    fun a b => decide (a < b)
  let labeled := labels.flatMap fun label =>
    let parts := (comps.zipIdx.filter (·.1.labels.contains label)).map fun (comp, i) =>
      (comp.trans.zipIdx.filter (·.1.label = label)).map fun (_, j) => (i, j)
    if parts.any (·.isEmpty) then [] else ParallelHybridAutomaton.step_combinationsCora parts
  unlabeled ++ labeled


-- =====================================  MAIN DEFINITION  ====================================== --

def ParallelHybridAutomaton.mergeTransitionSetsCora
    (comps : List (ParallelHybridAutomaton.ComponentCora 𝕋 N)) :
    Except String (List (Σ G, ParallelHybridAutomaton.JointCora 𝕋 N G)) :=
  -- 1. the participants of every jump
  let jumps := ParallelHybridAutomaton.step_participantsCora comps
  -- 2. their joint transitions
  jumps.mapM (ParallelHybridAutomaton.step_jointCora comps)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
