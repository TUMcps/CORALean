module

public import CORALean.ContDynamics.NeurNetContrSys.Operations.ControlNetEnclosePoly
public import CORALean.ContDynamics.NeurNetContrSysDT.Definitions.SwitchedNetLoop
public import CORALean.ContSet.PolyZonotope.Float.Operations.Materialise
public import CORALean.ContSet.PolyZonotope.Float.Operations.Mtimes
public import CORALean.ContSet.PolyZonotope.Float.Operations.Plus
public import CORALean.ContSet.Conversion.Float.Operations.PolyZonotope_to_ZonotopeFold
public import CORALean.Global.StepOf

@[expose] public section

/-!
# The switched loop on polynomial zonotopes

CORA's `example_neuralNet_reach_07_VCAS`, as CORA.cpp's VCAS benchmark runs it: per step the network
of the advisory is evaluated on the state set, the advisory that beats every other one on the whole
set is the next one, and the set is mapped by the plant. The actuation is `0` where the advisory
stays and the whole set complies, the segment from `0` to the advisory's where only a part may, and
the advisory's otherwise. The next advisory has to win strictly, so that a tie cannot hide another
one (CORA.cpp compares by `≤`). `none` is returned where no advisory wins.

## Inputs
* `L` – the loop
* `H` – number of steps
* `R` – state set
* `i` – advisory at the start

## Output
* the state set and the advisory after each step, or none
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n K : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The first advisory whose lowest score is above the highest one of every other. -/
@[step_of SwitchedNetLoop.reachPolyFloat]
def SwitchedNetLoop.step_winner (Y : Interval (Vec 𝕋 K)) : Option (Fin K) :=
  (List.finRange K).find? fun j =>
    (List.finRange K).all fun i => i == j || ltStrict (Y.sup i) (Y.inf j)

/-- Whether all of `[lo, hi]` complies with the advisory `j`. -/
@[step_of SwitchedNetLoop.reachPolyFloat]
def SwitchedNetLoop.step_allComply (L : SwitchedNetLoop 𝕋 n K) (j : Fin K) (lo hi : 𝕋) : Bool :=
  (L.comply j).any fun I => I.1.all (fun a => le a lo) && I.2.all fun b => le hi b

/-- Whether some of `[lo, hi]` may comply with the advisory `j`. -/
@[step_of SwitchedNetLoop.reachPolyFloat]
def SwitchedNetLoop.step_mayComply (L : SwitchedNetLoop 𝕋 n K) (j : Fin K) (lo hi : 𝕋) : Bool :=
  (L.comply j).any fun I => I.1.all (fun a => !ltStrict hi a) && I.2.all fun b => !ltStrict b lo

/-- The actuations of the step from `i` to `j` as a set on the line: `0`, the segment from `0` to
the advisory's, `a / 2 ± |a| / 2`, or the advisory's. -/
@[step_of SwitchedNetLoop.reachPolyFloat]
def SwitchedNetLoop.step_actuation (L : SwitchedNetLoop 𝕋 n K) (i j : Fin K) (lo hi : 𝕋) :
    Zonotope (Vec 𝕋 1) :=
  let pt := fun a : 𝕋 => (⟨0, fun _ => a, fun k => k.elim0, ⟨fun _ => zero, fun _ => zero⟩⟩ :
    Zonotope (Vec 𝕋 1))
  if j = i ∧ L.step_allComply j lo hi = true then pt zero
  else if j = i ∧ L.step_mayComply j lo hi = true then
    ⟨1, fun _ => half (L.act j), fun _ _ => half (absolute (L.act j)),
      ⟨fun _ => zero, fun _ => zero⟩⟩
  else pt (L.act j)

/-- The state set after the step from `i` to `j`: `A R ⊕ (d a ⊕ b)`. -/
@[step_of SwitchedNetLoop.reachPolyFloat]
def SwitchedNetLoop.step_plant (L : SwitchedNetLoop 𝕋 n K) (R : PolyZonotope (Vec 𝕋 n))
    (i j : Fin K) : PolyZonotope (Vec 𝕋 n) :=
  let box := R.zonotopeFold.interval                               -- R.zonotope().interval()
  let a := L.step_actuation i j (box.inf L.watch) (box.sup L.watch)
  let b : Zonotope (Vec 𝕋 n) := ⟨0, L.b, fun k => k.elim0, ⟨fun _ => zero, fun _ => zero⟩⟩
  let W := (Zonotope.mtimes (fun k (_ : Fin 1) => L.d k) a).plus b
  ((PolyZonotope.mtimes L.A R).plus W.ofIndep).materialise


-- =====================================  MAIN DEFINITION  ====================================== --

def SwitchedNetLoop.reachPolyFloat (L : SwitchedNetLoop 𝕋 n K) (H : ℕ)
    (R : PolyZonotope (Vec 𝕋 n)) (i : Fin K) : Option (List (PolyZonotope (Vec 𝕋 n) × Fin K)) :=
  match H with
  | 0 => some []
  | H + 1 => do
    -- the scores on the state set, and the advisory that wins on all of it
    let j ← SwitchedNetLoop.step_winner ((L.net i).enclosePoly R).zonotopeFold.interval
    -- the plant under its actuation
    let R' := L.step_plant R i j
    let rest ← L.reachPolyFloat H R' j
    pure ((R', j) :: rest)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
