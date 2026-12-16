module

public import CORALean.ContDynamics.NeurNetContrSys.Definitions.VerifyRunFloat
public import CORALean.Global.Float.FloatOps
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `NeurNetContrSys.verifyFloat`: the verdict of verify over floats, in CORA.cpp's order

CORA.cpp's `NeurNetContrSys::verify` (`verify.cpp`) on one thread, its reach and its checks of
points given. The first sample (step-major, then specification, then sample) of a simulated run
that violates a specification is confirmed if the reach from its start does not verify: falsified.
Else the whole box is reached; if it does not verify and `depth > 1`, it is cut in two and the
pieces are reached depth first, each failing piece cut again until `depth - 1` splits, where the
verdict is unknown. A piece is cut at the middle `(lo + hi) · 0.5` of the dimension of the largest
radius `(hi - lo) · 0.5` times the mean absolute sensitivity of the network at its center
(`sensitivity`), or of the largest radius relative to the whole box's (else), the first on ties.

## Inputs
* `lo` – lower ends of the box of the initial set
* `hi` – upper ends of the box
* `sensitivity` – the rule of the cut: by sensitivity, else the widest relative to the box
* `depth` – the levels of the split
* `violates` – per step, specification and sample whether the run's point violates it there
* `verdicts` – whether each reach verifies, in the order they run: the reach from the start of a
  violating run (if one), the whole set, the pieces
* `sens` – the network's sensitivity (outputs by states) at the center of the box, then of each
  piece in order

## Output
* the violating run, the verdict, the counts and the boxes of the pieces, the leaves and the cuts
-/

-- Authors:       Claude Opus 5.5
-- Written:       16-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The first violating run: its sample and its step, the steps first, then the specifications. -/
@[step_of NeurNetContrSys.verifyFloat]
def NeurNetContrSys.step_violating (violates : List (List (List Bool))) : Option (ℕ × ℕ) :=
  violates.zipIdx.findSome? fun (specs, k) =>
    specs.findSome? fun runs => (runs.findIdx? id).map (·, k)

/-- The index of the first largest entry (`std::max_element`), `0` for none. -/
@[step_of NeurNetContrSys.verifyFloat]
def NeurNetContrSys.step_firstLargest (xs : List 𝕋) : ℕ :=
  (xs.zipIdx.foldl (fun m (x, i) => match m with
    | none => some (i, x)
    | some (j, a) => if ltStrict a x then some (i, x) else some (j, a)) none).elim 0 (·.1)

/-- The natural number `m` as a float, by `m` exact additions of one. -/
@[step_of NeurNetContrSys.verifyFloat]
def NeurNetContrSys.step_count : ℕ → 𝕋
  | 0 => zero
  | m + 1 => addUp (NeurNetContrSys.step_count m) one

/-- The radius `(hi - lo) · 0.5` of a box. -/
@[step_of NeurNetContrSys.verifyFloat]
def NeurNetContrSys.step_radius (lo hi : Vec 𝕋 n) : Vec 𝕋 n :=
  fun i => mulUp (subUp (hi i) (lo i)) (half one)

/-- The dimension of the cut of the box `(lo, hi)`: the largest radius times the mean absolute
sensitivity `S` (rows the outputs), or the largest radius relative to `r₀`. -/
@[step_of NeurNetContrSys.verifyFloat]
def NeurNetContrSys.step_cut (sensitivity : Bool) (r₀ : Vec 𝕋 n) (S : Array (Array 𝕋))
    (lo hi : Vec 𝕋 n) : ℕ :=
  let r := NeurNetContrSys.step_radius lo hi
  if sensitivity then
    -- the mean over the outputs of the absolute sensitivity, times the radius
    let weight (i : Fin n) : 𝕋 := divUp (sumUp fun j : Fin S.size => absolute ((S[j]).getD i zero))
      (NeurNetContrSys.step_count S.size)
    NeurNetContrSys.step_firstLargest (List.ofFn fun i => mulUp (r i) (weight i))
  else
    -- the radius relative to the whole box's, zero where that is not positive
    NeurNetContrSys.step_firstLargest (List.ofFn fun i =>
      if ltStrict zero (r₀ i) then divUp (r i) (r₀ i) else zero)

/-- The two halves of the box cut at the middle of dimension `d`. -/
@[step_of NeurNetContrSys.verifyFloat]
def NeurNetContrSys.step_halves (lo hi : Vec 𝕋 n) (d : ℕ) :
    (Vec 𝕋 n × Vec 𝕋 n) × (Vec 𝕋 n × Vec 𝕋 n) :=
  let cut (v : Vec 𝕋 n) : Vec 𝕋 n := fun i =>
    if i.val = d then mulUp (addUp (lo i) (hi i)) (half one) else v i
  ((lo, cut hi), (cut lo, hi))

/-- The tree of pieces, depth first (the top of the stack is the lower half), from the stack of
pieces with their splits, the verdicts and the sensitivities of the pieces in order; `true` with
a piece that fails at the last level. `fuel` bounds the pieces. -/
@[step_of NeurNetContrSys.verifyFloat]
def NeurNetContrSys.step_tree (sensitivity : Bool) (depth : ℕ) (r₀ : Vec 𝕋 n) :
    ℕ → List ((Vec 𝕋 n × Vec 𝕋 n) × ℕ) → List Bool → List (Array (Array 𝕋)) →
    NeurNetContrSys.VerifyRun 𝕋 n → NeurNetContrSys.VerifyRun 𝕋 n × Bool
  | 0, _, _, _, run => (run, false)
  | _ + 1, [], _, _, run => (run, false)
  | fuel + 1, ((lo, hi), s) :: rest, verdicts, sens, run =>
    -- the piece reached
    let ok := verdicts.headD false
    let run := { run with
      reached := run.reached + 1
      maxSplits := max run.maxSplits s
      boxes := run.boxes ++ [(lo, hi)] }
    if ok then
      NeurNetContrSys.step_tree sensitivity depth r₀ fuel rest verdicts.tail sens.tail
        { run with
          verifiedPieces := run.verifiedPieces + 1
          leaves := run.leaves ++ [(lo, hi)] }
    else if depth ≤ s + 1 then (run, true)
    else
      -- cut it, the lower half on top
      let d := NeurNetContrSys.step_cut sensitivity r₀ (sens.headD #[]) lo hi
      let (l, u) := NeurNetContrSys.step_halves lo hi d
      NeurNetContrSys.step_tree sensitivity depth r₀ fuel ((l, s + 1) :: (u, s + 1) :: rest)
        verdicts.tail sens.tail { run with cuts := run.cuts ++ [d] }


-- =====================================  MAIN DEFINITION  ====================================== --

def NeurNetContrSys.verifyFloat (lo hi : Vec 𝕋 n) (sensitivity : Bool) (depth : ℕ)
    (violates : List (List (List Bool))) (verdicts : List Bool) (sens : List (Array (Array 𝕋))) :
    NeurNetContrSys.VerifyRun 𝕋 n :=
  -- 1. the first violating run of the simulation
  let violation := NeurNetContrSys.step_violating violates
  let run₀ : NeurNetContrSys.VerifyRun 𝕋 n := {
    violation := violation
    falsified := false
    verified := false
    reached := 0
    verifiedPieces := 0
    maxSplits := 0
    boxes := []
    leaves := []
    cuts := [] }
  -- 2. confirmed if the reach from its start does not verify
  if violation.isSome && !verdicts.headD true then { run₀ with falsified := true }
  else
    let verdicts := if violation.isSome then verdicts.tail else verdicts
    -- 3. the whole set
    let run := { run₀ with reached := 1 }
    if verdicts.headD false then { run with
      verified := true
      verifiedPieces := 1 }
    else if depth ≤ 1 then run
    else
      -- 4. the whole box cut at once, the pieces depth first
      let r₀ := NeurNetContrSys.step_radius lo hi
      let d := NeurNetContrSys.step_cut sensitivity r₀ (sens.headD #[]) lo hi
      let (l, u) := NeurNetContrSys.step_halves lo hi d
      let (run, failed) := NeurNetContrSys.step_tree sensitivity depth r₀ (verdicts.length + 1)
        [(l, 1), (u, 1)] verdicts.tail sens.tail { run with cuts := [d] }
      { run with verified := !failed }

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
