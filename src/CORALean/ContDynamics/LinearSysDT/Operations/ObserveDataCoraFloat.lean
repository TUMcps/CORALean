module

public import CORALean.Global.Float.FloatOps
public import CORALean.Global.StepOf

@[expose] public section

/-!
# CORA.cpp's data of the set-based observers, in floats

What every observer of CORA.cpp's `LinearSysDT::observe` reads from the system and the problem
(`priv_observe_data`), in its order, so that a run at the round-to-nearest scalar is CORA.cpp's bit
for bit: the measurement `y(k)` without the known part of the output, `(y(k) - D u(k)) - k`, and the
known part of each step, `(0 + B u(k)) + c`. A term whose matrix or input is absent is left out, as
CORA.cpp leaves it out, rather than added as zero. The disturbance and the noise sets are mapped by
`E` and `F` with `Zonotope.mtimes`; the observers of [1] read the sets as they come out of this.

## Inputs
* `B` – the input matrix, if any
* `c` – the state offset, if any
* `D` – the feedthrough matrix, if any
* `k` – the output offset, if any
* `u` – the inputs, one per step (the last measurement may have none)
* `y` – the measurements, one per step

## Output
* the measurements without the known part of the output, and the known parts of the steps

## References

* [1] [M. Althoff. "Guaranteed State Estimation in CORA 2021". 8th International Workshop on Applied
      Verification of Continuous and Hybrid Systems (ARCH21),
      2021.](../../../../../references/2021/althoff-arch-state-estimation.md)
-/

-- Authors:       Claude Opus 5.5
-- Written:       17-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n m p : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

namespace LinearSysDT

/-- The measurement `y` without `D u` (when there is an input and `D`) and then without `k`. -/
@[step_of LinearSysDT.observeDataCoraFloat]
def step_measurementCoraFloat (D : Option (Mat 𝕋 p m)) (k : Option (Vec 𝕋 p))
    (u : Option (Vec 𝕋 m)) (y : Vec 𝕋 p) : Vec 𝕋 p :=
  let y₁ : Vec 𝕋 p := match u, D with
    | some u, some D => fun i => subDown (y i) (mulVecDown D u i)
    | _, _ => y
  match k with
  | some k => fun i => subDown (y₁ i) (k i)
  | none => y₁

/-- The known part of a step: the zero vector plus `B u` (when there is an input and `B`), then
plus `c`. -/
@[step_of LinearSysDT.observeDataCoraFloat]
def step_driftCoraFloat (B : Option (Mat 𝕋 n m)) (c : Option (Vec 𝕋 n))
    (u : Option (Vec 𝕋 m)) : Vec 𝕋 n :=
  let d₀ : Vec 𝕋 n := fun _ => zero
  let d₁ : Vec 𝕋 n := match u, B with
    | some u, some B => fun i => addDown (d₀ i) (mulVecDown B u i)
    | _, _ => d₀
  match c with
  | some c => fun i => addDown (d₁ i) (c i)
  | none => d₁

end LinearSysDT


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The measurements without the known part of the output, one per measurement, and the known
parts of the steps, one fewer. -/
def LinearSysDT.observeDataCoraFloat (B : Option (Mat 𝕋 n m)) (c : Option (Vec 𝕋 n))
    (D : Option (Mat 𝕋 p m)) (k : Option (Vec 𝕋 p)) (u : List (Vec 𝕋 m)) (y : List (Vec 𝕋 p)) :
    List (Vec 𝕋 p) × List (Vec 𝕋 n) :=
  (y.mapIdx fun i yi => LinearSysDT.step_measurementCoraFloat D k u[i]? yi,
    (List.range (y.length - 1)).map fun i => LinearSysDT.step_driftCoraFloat B c u[i]?)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
