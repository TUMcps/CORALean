module

public import CORALean.NN.Layers.Operations.PolyCellBracket
public import CORALean.NN.Layers.Operations.SigmoidEnclosure
public import CORALean.NN.Layers.Operations.BracketError
public import CORALean.NN.Layers.Operations.PolyRelaxationOfBracket
public import CORALean.NN.Layers.Definitions.ActivationName
public import CORALean.Global.StepOf

@[expose] public section

/-!
# The error of a fitted polynomial on a range

CORA's `computeApproxError` [1], sound for a given fit: the bracket of the activation minus the
polynomial over cells (`polyCellBracket`), the constant moved to its middle and the radius of the
moved polynomial, rounding included. The ReLU's two linear pieces are bracketed apart, so `0` is a
border.

## Inputs
* `f` – the activation: `relu`, `sigmoid` or `tanh`
* `k` – reduction depth of the exponential
* `N` – cells (per piece of the ReLU)
* `c` – coefficients of the fit, the constant first
* `l` – lower end of the range
* `u` – upper end of the range

## Output
* the recentered coefficients and the error radius, `none` for another activation or a NaN

## References

* [1] [T. Ladner and M. Althoff. "Automatic Abstraction Refinement in Neural Network Verification
      using Sensitivity Analysis". Proceedings of the 26th ACM International Conference on Hybrid
      Systems: Computation and Control,
      2023.](../../../../../references/2023/ladner-hscc-abstraction-refinement.md)
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float Float.FloatOps Float.SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- `tanh a = 2 σ(2a) - 1`, rounded outward. -/
@[step_of polyErrorFit]
def step_tanhEnclosure (k : ℕ) : Enclosure 𝕋 where
  enclose a :=
    let lo := ((sigmoidEnclosure k).enclose (addDown a a)).inf
    let hi := ((sigmoidEnclosure k).enclose (addUp a a)).sup
    ⟨subDown (addDown lo lo) one, subUp (addUp hi hi) one⟩

/-- `σ'' = s (1 - s) (1 - 2 s)` over a cell, `s = σ` rising between its ends. -/
@[step_of polyErrorFit]
def step_sigmoidSecond (k : ℕ) (a b : 𝕋) : Interval 𝕋 :=
  let s : Interval 𝕋 :=
    ⟨((sigmoidEnclosure k).enclose a).inf, ((sigmoidEnclosure k).enclose b).sup⟩
  let r : Interval 𝕋 := ⟨subDown one s.sup, subUp one s.inf⟩
  let q : Interval 𝕋 := ⟨subDown one (addUp s.sup s.sup), subUp one (addDown s.inf s.inf)⟩
  Taylm.rangeMul (Taylm.rangeMul s r) q

/-- `tanh'' = -2 t (1 - t) (1 + t)` over a cell, `t = tanh` rising between its ends. -/
@[step_of polyErrorFit]
def step_tanhSecond (k : ℕ) (a b : 𝕋) : Interval 𝕋 :=
  let t : Interval 𝕋 :=
    ⟨((step_tanhEnclosure k).enclose a).inf, ((step_tanhEnclosure k).enclose b).sup⟩
  let r : Interval 𝕋 := ⟨subDown one t.sup, subUp one t.inf⟩
  let q : Interval 𝕋 := ⟨addDown one t.inf, addUp one t.sup⟩
  let m2 : Interval 𝕋 := ⟨neg (addUp one one), neg (addDown one one)⟩
  Taylm.rangeMul m2 (Taylm.rangeMul (Taylm.rangeMul t r) q)

/-- The ReLU's bracket: `0 - p` below zero, `x - p` above. -/
@[step_of polyErrorFit]
def step_reluBracket (N : ℕ) (c : Fin (n + 1) → 𝕋) (l u : 𝕋) : Option (𝕋 × 𝕋) :=
  let flat : 𝕋 → 𝕋 → Interval 𝕋 := fun _ _ => ⟨zero, zero⟩
  -- one piece where the range keeps its sign, else both, split at `0`
  if le u zero then polyCellBracket ⟨fun _ => ⟨zero, zero⟩⟩ flat c N l u
  else if le zero l then polyCellBracket ⟨fun a => ⟨a, a⟩⟩ flat c N l u
  else (polyCellBracket ⟨fun _ => ⟨zero, zero⟩⟩ flat c N l zero).bind fun x =>
    (polyCellBracket ⟨fun a => ⟨a, a⟩⟩ flat c N zero u).map fun y =>
      (minimum x.1 y.1, maximum x.2 y.2)


-- =====================================  MAIN DEFINITION  ====================================== --

def polyErrorFit (f : ActivationName) (k N : ℕ) (c : Fin (n + 1) → 𝕋) (l u : 𝕋) :
    Option ((Fin (n + 1) → 𝕋) × 𝕋) :=
  let bracket := match f with
    | .relu => step_reluBracket N c l u
    | .sigmoid => polyCellBracket (sigmoidEnclosure k) (step_sigmoidSecond k) c N l u
    | .tanh => polyCellBracket (step_tanhEnclosure k) (step_tanhSecond k) c N l u
    | _ => none
  bracket.map fun b => (shiftConst c (bracketShift b.1 b.2), bracketError (c 0) b.1 b.2)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
