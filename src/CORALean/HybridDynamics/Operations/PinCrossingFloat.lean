module

public import CORALean.ContSet.Conversion.Float.Operations.Interval_to_Zonotope
public import CORALean.ContSet.Conversion.Float.Operations.Zonotope_to_Interval
public import CORALean.ContSet.Interval.Float.Operations.MatMul
public import CORALean.ContSet.Interval.Float.Operations.Basic
public import CORALean.ContSet.ZonoBundle.Float.Instances
public import CORALean.ContSet.ZonoBundle.Float.Operations.BoxMeet
public import CORALean.ContSet.ZonoBundle.Float.Operations.Basic
public import CORALean.ContSet.ZonoBundle.Float.Operations.SupportBound
public import CORALean.ContSet.Zonotope.Float.Instances
public import CORALean.Global.StepOf
public import CORALean.HybridDynamics.Definitions.FlowTube

@[expose] public section

/-!
# `Location.pinCrossingFloat`

The sound form of CORA's special case of a hyperplane crossed exactly at a step (`potInt`), a clock
that reaches its bound: CORA keeps the set at the end of the step if it touches the hyperplane,
which says nothing about the time of the crossing. Here the speed of the flow pins it. Let `F` be a
box of `A x + v` over all sets of the crossing with `|n·f| ≥ m > 0` of one sign for `f ∈ F`, and let
`|n·x - γ| ≤ e` on the set `P` at the start or at the end of the first step. The flow then crosses
within `r = e / m` of that time and its state is within `r |F|` of the one there: `P ⊕ [-r |F|, r
|F|]` takes the place of the sets. `none`, all sets are kept, unless a sign is certain and `r ≤ 2⁻¹⁰
Δt`.

## Inputs
* `A` – float system matrix
* `V` – float input set in the state space
* `nv` – normal of the hyperplane
* `γ` – offset of the hyperplane
* `Δt` – step size
* `P₀` – set at the start of the first step
* `w₀` – first window of the crossing
* `ws` – other windows of the crossing

## Output
* the set of the crossing with the bounds of its time, none if it is not pinned
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float CORALean.Float.FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The box of the flow `A x + v` over a bundle. -/
@[step_of Location.pinCrossingFloat]
def Location.step_pinFlow (A : Mat 𝕋 n n) (V : Zonotope (Vec 𝕋 n)) (R : ZonoBundle (Vec 𝕋 n)) :
    Interval (Vec 𝕋 n) :=
  R.boxMeet fun Z =>
    (Mtimes.mtimes (𝕄 := Mat 𝕋) (ContSet := 𝒵[𝕋]) A Z ⊞ V : Zonotope (Vec 𝕋 n)).interval

/-- The least speed along `nv` of a flow in the box `F`, in one of the two directions. -/
@[step_of Location.pinCrossingFloat]
def Location.step_pinSpeed (nv : Vec 𝕋 n) (F : Interval (Vec 𝕋 n)) : Option 𝕋 :=
  let D := Interval.matMul (Interval.point fun (_ : Fin 1) j => nv j)
    (⟨fun j (_ : Fin 1) => F.inf j, fun j _ => F.sup j⟩ : Interval (Mat 𝕋 n 1))  -- n·F
  if ltStrict zero (D.inf 0 0) then some (D.inf 0 0)
  else if ltStrict (D.sup 0 0) zero then some (neg (D.sup 0 0)) else none

/-- An upper bound of `|nv·x - γ|` over a bundle with a member. -/
@[step_of Location.pinCrossingFloat]
def Location.step_pinDist (nv : Vec 𝕋 n) (γ : 𝕋) (P : ZonoBundle (Vec 𝕋 n)) (hk : 0 < P.k) : 𝕋 :=
  let up := (P.boundDot (c := Real.HPolytope.rowLin (toRealMat (fun _ : Fin 1 => nv)) 0) hk nv
    fun _ => rfl).val
  let down := (P.boundDot (c := Real.HPolytope.rowLin (toRealMat (fun _ : Fin 1 => -nv)) 0) hk (-nv)
    fun _ => rfl).val
  maximum (subUp up γ) (addUp down γ)

/-- The bundle widened by `[-r |F|, r |F|]`, member by member. -/
@[step_of Location.pinCrossingFloat]
def Location.step_pinWiden (r : 𝕋) (F : Interval (Vec 𝕋 n)) (P : ZonoBundle (Vec 𝕋 n)) :
    ZonoBundle (Vec 𝕋 n) :=
  let d : Interval (Vec 𝕋 n) := (Interval.point fun i =>
    mulUp r (maximum (absolute (F.inf i)) (absolute (F.sup i)))).materialise
  let box := (⟨-d.sup, d.sup⟩ : Interval (Vec 𝕋 n)).zonotope
  ZonoBundle.ofList ((List.ofFn P.Z).map fun Z => Z.plus box)


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The set and the time of a crossing that its speed pins to the start or the end of its first
step. -/
def Location.pinCrossingFloat (A : Mat 𝕋 n n) (V : Zonotope (Vec 𝕋 n)) (nv : Vec 𝕋 n) (γ Δt : 𝕋)
    (P₀ : ZonoBundle (Vec 𝕋 n)) (w₀ : FlowWindow (ZonoBundle (Vec 𝕋 n)) 𝕋)
    (ws : List (FlowWindow (ZonoBundle (Vec 𝕋 n)) 𝕋)) :
    Option (ZonoBundle (Vec 𝕋 n) × 𝕋 × 𝕋) :=
  if (w₀ :: ws).any fun w => w.set.k == 0 then none else
  -- 1. the box of the flow over the sets of the crossing, and its speed along `nv`
  let F := Interval.orList (Location.step_pinFlow A V w₀.set)
    (ws.map fun w => Location.step_pinFlow A V w.set)
  match Location.step_pinSpeed nv F with
  | none => none
  | some m =>
  if hk : 0 < P₀.k ∧ 0 < w₀.stop.k then
    -- 2. the time that the distance of the two sets to the hyperplane leaves
    let r₀ := divUp (Location.step_pinDist nv γ P₀ hk.1) m
    let r₁ := divUp (Location.step_pinDist nv γ w₀.stop hk.2) m
    let limit := mulDown (half^[10] one) Δt
    -- 3. the nearer of the two, if it is near
    if le r₁ r₀ then
      if le r₁ limit then
        some (Location.step_pinWiden r₁ F w₀.stop, subDown w₀.stopDown r₁, addUp w₀.stopUp r₁)
      else none
    else if le r₀ limit then
      some (Location.step_pinWiden r₀ F P₀, subDown w₀.startDown r₀, addUp w₀.startUp r₀)
    else none
  else none

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
