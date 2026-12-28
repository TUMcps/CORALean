module

public import CORALean.HybridDynamics.Parallel.Operations.OutputsCora
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `ParallelHybridAutomaton.mergeFlowsLinearCora`

CORA.cpp's `ParallelHybridAutomaton::merge_flows` of linear flows in its order, so that a run at
the round-to-nearest scalar is CORA.cpp's bit for bit on its lean backend. The joint `A` (`N × N`),
`B` (`N × G`) and `c` start at `0`. Component by component and row `r` by row, with `R` its joint
state: `A R (stateBind j) += A r j` for every state `j`, `c R += c r`, and for every input `j` of
weight `w = B r j`: `B R a += w` if it is global input `a`, else `A R s += w * C c l s` for every
joint state `s` (output `l` of component `c`, `outputsCora`). Each `+=` and each product is
rounded once. `ParallelHybridAutomaton.mergeFlowsLinearSys` is the real form (with CORA's
feedthrough, disturbances and noise), whose flow law is `mergeFlowsLinearSys_isFlowLaw`.

## Inputs
* `G` – the number of global inputs
* `comps` – the components in their locations

## Output
* the joint `A`, `B` and `c`
-/

-- Authors:       Claude Opus 5.5
-- Written:       17-December-2026
-- Last update:   28-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {N : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The additions of input `j` of a component to row `r`: a global input into `B`, an output of a
component into `A`. -/
@[step_of ParallelHybridAutomaton.mergeFlowsLinearCora]
def ParallelHybridAutomaton.step_inputCora (outputs : List (Σ p, Mat 𝕋 p N))
    (comp : ParallelHybridAutomaton.ComponentCora 𝕋 N) (r : Fin comp.n) (j : Fin comp.m) :
    List ((ℕ × ℕ) × 𝕋) × List ((ℕ × ℕ) × 𝕋) :=
  let R := (comp.stateBind r).val
  let w := comp.B r j
  match comp.binds[j.val]? with
  | some (none, a) => ([], [((R, a), w)])
  | some (some c, l) => match outputs[c]? with
    | some ⟨p, C⟩ => if h : l < p then
        ((List.range N).filterMap fun s => if hs : s < N then
          some ((R, s), mulUp w (C ⟨l, h⟩ ⟨s, hs⟩)) else none, [])
      else ([], [])
    | none => ([], [])
  | none => ([], [])

/-- The additions of one component in CORA.cpp's order: to `A` at `(R, s)`, to `B` at `(R, a)`
and to `c` at `R`. -/
@[step_of ParallelHybridAutomaton.mergeFlowsLinearCora]
def ParallelHybridAutomaton.step_addsCora (outputs : List (Σ p, Mat 𝕋 p N))
    (comp : ParallelHybridAutomaton.ComponentCora 𝕋 N) :
    List ((ℕ × ℕ) × 𝕋) × List ((ℕ × ℕ) × 𝕋) × List (ℕ × 𝕋) :=
  (List.finRange comp.n).foldl (fun (accA, accB, accC) r =>
    let R := (comp.stateBind r).val
    -- the flow in its block
    let ownA := (List.finRange comp.n).map fun j => ((R, (comp.stateBind j).val), comp.A r j)
    let inputs := (List.finRange comp.m).map
      (ParallelHybridAutomaton.step_inputCora outputs comp r)
    (accA ++ ownA ++ inputs.flatMap (·.1), accB ++ inputs.flatMap (·.2), accC ++ [(R, comp.c r)]))
    ([], [], [])

/-- The entry at `at` of the additions, from `0`: one rounding per addition, none without one. -/
@[step_of ParallelHybridAutomaton.mergeFlowsLinearCora]
def ParallelHybridAutomaton.step_entryCora {κ : Type} [DecidableEq κ] (adds : List (κ × 𝕋))
    (at_ : κ) : 𝕋 :=
  adds.foldl (fun acc (k, v) => if k = at_ then addUp acc v else acc) zero


-- =====================================  MAIN DEFINITION  ====================================== --

def ParallelHybridAutomaton.mergeFlowsLinearCora (G : ℕ)
    (comps : List (ParallelHybridAutomaton.ComponentCora 𝕋 N)) :
    Mat 𝕋 N N × Mat 𝕋 N G × Vec 𝕋 N :=
  -- 1. the outputs of the components on the joint state
  let outputs := ParallelHybridAutomaton.outputsCora comps
  -- 2. the additions of the components, one after the other
  let adds := comps.map (ParallelHybridAutomaton.step_addsCora outputs)
  let addsA := adds.flatMap (·.1)
  let addsB := adds.flatMap (·.2.1)
  let addsC := adds.flatMap (·.2.2)
  -- 3. the joint matrices
  (fun R s => ParallelHybridAutomaton.step_entryCora addsA (R.val, s.val),
   fun R a => ParallelHybridAutomaton.step_entryCora addsB (R.val, a.val),
   fun R => ParallelHybridAutomaton.step_entryCora addsC R.val)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
