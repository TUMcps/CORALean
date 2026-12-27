module

public import CORALean.ContDynamics.LinearSys.Definitions.AdaptiveSoundStep
public import CORALean.ContDynamics.LinearSys.Definitions.VerifyDistances
public import CORALean.ContDynamics.LinearSys.Operations.VerifyContainmentFloat
public import CORALean.ContDynamics.LinearSys.Operations.VerifyHullLengthFloat
public import CORALean.ContDynamics.LinearSys.Operations.VerifyInnerExcessFloat
public import CORALean.ContDynamics.LinearSys.Operations.VerifyMeetsFloat
public import CORALean.ContDynamics.LinearSys.Operations.VerifyPolytopesFloat

@[expose] public section

/-!
# `LinearSys.verifyZonotopeRefineFloat`, the search after a pass

CORA's `priv_verifyRA_zonotope` between two passes: the distances of the outer and inner
approximations to the safe and the unsafe sets, then a witness where an inner approximation violates
a specification, a tenth of the error bound where the outer ones meet none, else the error bound
scaled by the distance closest to a decision over the error of its step, within `[0.1, 0.9]` of the
last bound. Nothing here is a verdict: the passes and the witnesses that follow are proven
(`LinearSys.verifyZonotopeRunFloat_sound`), and each next bound is positive and smaller by the
factor `LinearSys.verifyShrink` (`LinearSys.verifyZonotopeRefineFloat_next`).

## Inputs
* `specs` – float safe and unsafe sets in the output space
* `steps` – steps of the pass with their errors and output sets
* `asked` – per specification the stretches of cells open before the pass
* `left` – per specification the stretches of cells open after it
* `e` – float error bound of the pass
* `factors` – refinements by a factor before

## Output
* the distances with their steps and what follows; an error a linear program raises
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {q : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The output set of a step that shares a cell with the open stretches of specification `spec`. -/
@[step_of LinearSys.verifyZonotopeRefineFloat]
def LinearSys.step_refineSet (asked : List (List (ℕ × ℕ))) (spec : ℕ)
    (s : LinearSys.AdaptiveSoundStep 𝕋 q) : Option (LinearSys.VerifyZono 𝕋 q) :=
  if (asked.getD spec []).any fun c => s.start < c.2 && c.1 < s.start + s.width then
    s.sets.map (·.1)
  else none

/-- The step other than `j` whose set leaves the safe set `P` furthest beyond its error. -/
@[step_of LinearSys.verifyZonotopeRefineFloat]
def LinearSys.step_refineFurthest (asked : List (List (ℕ × ℕ)))
    (steps : List (LinearSys.AdaptiveSoundStep 𝕋 q)) (P : LinearSys.VerifyPolytope 𝕋 q) (j : ℕ) :
    Option ℕ :=
  (steps.zipIdx.foldl (fun (far : Option ℕ × 𝕋) s =>
    match if s.2 = j then none else LinearSys.step_refineSet asked P.spec s.1 with
    | none => far
    | some Z =>
      let d := subUp (LinearSys.verifyContainmentFloat Z P) s.1.error
      if ltStrict far.2 d then (some s.2, d) else far) (none, zero)).1

/-- The radius `√q ε` of the ball of the 1-norm that holds the error `ε` of a step. -/
@[step_of LinearSys.verifyZonotopeRefineFloat]
def LinearSys.step_refineRadius (q : ℕ) (error : 𝕋) : 𝕋 := mulUp (sqrtUp 60 (ratUp q)) error

/-- The distances to the safe sets, up to a step whose inner approximation leaves one: that
specification, the step and the furthest other one, where a witness is sought. -/
@[step_of LinearSys.verifyZonotopeRefineFloat]
def LinearSys.step_refineSafe (safe : List (LinearSys.VerifyPolytope 𝕋 q))
    (steps : List (LinearSys.AdaptiveSoundStep 𝕋 q)) (asked : List (List (ℕ × ℕ)))
    (D₀ : LinearSys.VerifyDistances 𝕋) :
    Except String (LinearSys.VerifyDistances 𝕋 × Option (ℕ × ℕ × Option ℕ)) := do
  let mut D := D₀
  for P in safe do
    for (s, j) in steps.zipIdx do
      let some Z := LinearSys.step_refineSet asked P.spec s | continue
      let d := LinearSys.verifyContainmentFloat Z P
      if ltStrict D.go d then D := { D with go := d, stepGo := some j }
      let violated := (P.spec, j, LinearSys.step_refineFurthest asked steps P j)
      if ltStrict s.error d then
        -- one halfspace across an axis needs no inner approximation
        if P.axis then return (D, some violated)
        let inner ← LinearSys.verifyInnerExcessFloat Z (LinearSys.step_refineRadius q s.error) P
        let some d := inner | continue
        if ltStrict zero d then return (D, some violated)
        if ltStrict D.gi d then D := { D with gi := d, stepGi := some j }
      else
        let d := subUp d s.error
        if ltStrict D.gi d then D := { D with gi := d, stepGi := some j }
  return (D, none)

/-- The distances to the unsafe sets; one of the inner approximation up to `1e-9`, the solver's
accuracy, counts as 0. -/
@[step_of LinearSys.verifyZonotopeRefineFloat]
def LinearSys.step_refineUnsafe (unsafeSets : List (LinearSys.VerifyPolytope 𝕋 q))
    (steps : List (LinearSys.AdaptiveSoundStep 𝕋 q)) (asked : List (List (ℕ × ℕ)))
    (D₀ : LinearSys.VerifyDistances 𝕋) : Except String (LinearSys.VerifyDistances 𝕋) := do
  let mut D := D₀
  for P in unsafeSets do
    for (s, j) in steps.zipIdx do
      let some Z := LinearSys.step_refineSet asked P.spec s | continue
      if !(← LinearSys.verifyMeetsFloat Z P) then continue
      if let some d ← LinearSys.verifyHullLengthFloat Z P then
        if ltStrict D.fo d then D := { D with fo := d, stepFo := some j }
      if let some d ← LinearSys.verifyInnerGapFloat Z (LinearSys.step_refineRadius q s.error) P then
        let d := if le d (ratUp (4835703278458517 / 2 ^ 82)) then zero else d
        if ltStrict d D.fi then D := { D with fi := d, stepFi := some j, specFi := P.spec }
  return D

/-- The next error bound: a tenth of `e` by a factor, or `e d / ε` by the distance `d` over the
error `ε` of its step, at least a tenth and at most nine tenths of `e`; none if not positive. -/
@[step_of LinearSys.verifyZonotopeRefineFloat]
def LinearSys.step_refineBound (e : 𝕋) (byDistance : Option (𝕋 × 𝕋)) :
    LinearSys.VerifyChoice 𝕋 :=
  let tenth := mulDown (ratDown (3602879701896397 / 2 ^ 55)) e
  let e' := match byDistance with
    | none => tenth
    | some (d, ε) => maximum tenth (minimum (divDown (mulDown d e) ε)
      (mulDown (ratDown LinearSys.verifyShrink) e))
  if ltStrict zero e' then .next e' else .failed

/-- What follows from the distances of a pass without a violated safe set. -/
@[step_of LinearSys.verifyZonotopeRefineFloat]
def LinearSys.step_refineChoice (D : LinearSys.VerifyDistances 𝕋) (errorOf : ℕ → 𝕋)
    (progress : Bool) (e : 𝕋) (factors : ℕ) : LinearSys.VerifyChoice 𝕋 :=
  let isZero := fun d : 𝕋 => le d zero && le zero d
  let apart := le D.go zero && le D.fo zero                             -- no outer set meets one
  -- an inner approximation meets an unsafe set
  if isZero D.fi && !apart then .witness D.specFi (D.stepFi.getD 0) none
  -- only the flags are not verified yet: by a factor, three times and while it gains cells
  else if apart then
    if 2 < factors || (0 < factors && !progress) then .spent else LinearSys.step_refineBound e none
  else
    -- the distance closest to a decision; an outer one counts where a step has it
    let inner := if ltStrict (neg D.gi) D.fi then (neg D.gi, D.stepGi) else (D.fi, D.stepFi)
    let fo := if D.stepFo.isSome && !isZero D.fo && ltStrict D.fo inner.1 then (D.fo, D.stepFo)
      else inner
    let go := if D.stepGo.isSome && le zero D.go && ltStrict D.go fo.1 then (D.go, D.stepGo) else fo
    match go.2 with
    | none => .failed
    | some j => LinearSys.step_refineBound e (some (go.1, errorOf j))


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The distances of the pass, the safe sets first, and the choice they lead to. -/
def LinearSys.verifyZonotopeRefineFloat (specs : List (LinearSys.VerifySpecSet 𝕋 q))
    (steps : List (LinearSys.AdaptiveSoundStep 𝕋 q)) (asked left : List (List (ℕ × ℕ))) (e : 𝕋)
    (factors : ℕ) : Except String (LinearSys.VerifyDistances 𝕋 × LinearSys.VerifyChoice 𝕋) := do
  let (safe, unsafeSets) := LinearSys.verifyPolytopesFloat specs
  let inf : 𝕋 := divUp one zero
  let start : LinearSys.VerifyDistances 𝕋 :=
    ⟨neg inf, neg inf, neg inf, inf, none, none, none, none, 0⟩
  let (D, violated) ← LinearSys.step_refineSafe safe steps asked start
  if let some (spec, j, furthest) := violated then return (D, .witness spec j furthest)
  let D ← LinearSys.step_refineUnsafe unsafeSets steps asked D
  let cells := fun U : List (List (ℕ × ℕ)) => (U.map fun U => (U.map fun c => c.2 - c.1).sum).sum
  let errorOf := fun j => (steps[j]?.map (·.error)).getD zero
  return (D, LinearSys.step_refineChoice D errorOf (cells left < cells asked) e factors)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
