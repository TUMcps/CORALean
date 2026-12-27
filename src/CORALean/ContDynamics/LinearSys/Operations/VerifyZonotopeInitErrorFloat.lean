module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.SuggestExpmFloat
public import CORALean.ContDynamics.LinearSys.Operations.Basic
public import CORALean.ContDynamics.LinearSys.Operations.SimulateOde45Float
public import CORALean.ContDynamics.LinearSys.Operations.VerifyPolytopesFloat

@[expose] public section

/-!
# `LinearSys.verifyZonotopeInitErrorFloat`, the first error bound of the zonotope verification

CORA's `aux_initError`: trajectories without an input from the facet centers of the initial set's
hull (the ten longest edges at most), the first by `ode45`, the others by a suggested exponential at
steps twice its mean one. Every output bounds the error by its distance to a specification times a
scale `10 - 9 t / t_f`: at the time of the point for a safe set, at its smallest for an unsafe one.

A suggestion: a returned bound is positive (`LinearSys.verifyZonotopeInitErrorFloat_pos`), and the
verdict holds for any (`LinearSys.verifyZonotopeRunFloat_sound`).

## Inputs
* `A` – float system matrix
* `C` – float output matrix
* `c` – float center of the initial set
* `G` – float generators of the initial set
* `specs` – float safe and unsafe sets in the output space
* `tFinal` – horizon

## Output
* the first error bound, none if the simulation stops or the bound is not a positive number
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n m q : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The points sampled: `c ± rᵢ eᵢ` for the axes with a radius, the ten largest at most in the order
of their radii; the center for a point. -/
@[step_of LinearSys.verifyZonotopeInitErrorFloat]
def LinearSys.step_initPoints (c : Vec 𝕋 n) (G : Mat 𝕋 n m) : List (Array 𝕋) :=
  let r := Array.ofFn fun i =>
    (List.finRange m).foldl (fun s j => addUp s (absolute (G i j))) zero
  let radius := fun i : Fin n => r.getD i zero
  let axes := (List.finRange n).filter fun i => !(le (radius i) zero && le zero (radius i))
  let axes := if 10 < axes.length then
    (axes.mergeSort fun i j => !ltStrict (radius i) (radius j)).take 10 else axes
  let center := Array.ofFn c
  if axes.isEmpty then [center] else
    [one, neg one].flatMap fun s => axes.map fun i => center.modify i.1 fun x =>
      addUp x (mulUp s (radius i))

/-- How far an output is from leaving or reaching the set: the nearest plane from inside (up to
`1e-12`), the excess over the rows, summed, from outside. -/
@[step_of LinearSys.verifyZonotopeInitErrorFloat]
def LinearSys.step_initDistance (P : LinearSys.VerifyPolytope 𝕋 q) (y : Vec 𝕋 q) : 𝕋 :=
  let past := P.rows.map fun ab => (LinearSys.verifyDotFloat ab.1 y, ab.2)
  let outside := past.any fun d =>
    ltStrict (addUp d.2 (ratUp (4951760157141521 / 2 ^ 92))) d.1
  if outside then past.foldl (fun s d => addUp s (maximum zero (subUp d.1 d.2))) zero
  else past.foldl (fun s d => minimum s (absolute (subUp d.1 d.2))) (divUp one zero)

/-- The scale `10 - 9 / t_end t`. -/
@[step_of LinearSys.verifyZonotopeInitErrorFloat]
def LinearSys.step_initScale (tEnd t : 𝕋) : 𝕋 := subUp (ratUp 10) (mulUp (divUp (ratUp 9) tEnd) t)

/-- The bound after the points of trajectories at the times `ts`. -/
@[step_of LinearSys.verifyZonotopeInitErrorFloat]
def LinearSys.step_initTrajectory (C : Mat 𝕋 q n)
    (safe unsafeSets : List (LinearSys.VerifyPolytope 𝕋 q)) (ts : Array 𝕋)
    (at' : ℕ → List (Array 𝕋)) (ε : 𝕋) : 𝕋 :=
  let tEnd := ts.back?.getD zero
  let least := ts.foldl (fun s t => minimum s (LinearSys.step_initScale tEnd t)) (divUp one zero)
  let smaller := fun (ε d : 𝕋) => if ltStrict d ε then d else ε           -- a NaN is passed over
  (List.range ts.size).foldl (fun ε j => (at' j).foldl (fun ε x =>
    let out := Array.ofFn fun i => LinearSys.verifyDotFloat (C i) fun l => x.getD l zero
    let y : Vec 𝕋 q := fun i => out.getD i zero
    let scale := LinearSys.step_initScale tEnd (ts.getD j zero)
    let ε := unsafeSets.foldl (fun ε P =>
      smaller ε (mulUp (LinearSys.step_initDistance P y) least)) ε
    safe.foldl (fun ε P => smaller ε (mulUp (LinearSys.step_initDistance P y) scale)) ε) ε) ε


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The bound over the first point's simulation, then over the other points at equal steps. -/
def LinearSys.verifyZonotopeInitErrorFloat [SoundFloatArithmetic 𝕋] [ToRat 𝕋] (A : Mat 𝕋 n n)
    (C : Mat 𝕋 q n) (c : Vec 𝕋 n) (G : Mat 𝕋 n m) (specs : List (LinearSys.VerifySpecSet 𝕋 q))
    (tFinal : 𝕋) : Option 𝕋 := do
  let (safe, unsafeSets) := LinearSys.verifyPolytopesFloat specs
  let points := LinearSys.step_initPoints c G
  let A' := Array.ofFn fun i => Array.ofFn (A i)
  let bound := LinearSys.step_initTrajectory C safe unsafeSets
  -- the first point's trajectory at the steps of ode45
  let (ts, xs) ← LinearSys.simulateOde45Float A' (points.headD #[]) tFinal
  let ε := bound ts (fun j => [xs.getD j #[]]) (divUp one zero)
  -- the others at steps of twice the mean one, by a suggested exponential
  let steps := (ts.size - 1) / 2
  let Δt := divUp tFinal (ratUp steps)
  let ts := (List.range (steps + 1)).toArray.map fun j : ℕ => mulUp (ratUp j) Δt
  let ε := bound ts (fun j =>
    let E := MatExp.suggestExpmFloat (A'.map fun row => row.map fun a => mulUp a (ts.getD j zero))
    points.tail.map fun x => E.map fun row => (List.range n).foldl (fun s l =>
      addUp s (mulUp (row.getD l zero) (x.getD l zero))) zero) ε
  if ltStrict zero ε && ltStrict ε (divUp one zero) then some ε else none

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
