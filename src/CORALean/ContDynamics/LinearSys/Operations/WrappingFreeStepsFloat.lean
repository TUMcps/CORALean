module

public import CORALean.ContSet.Zonotope.Float.Instances
public import CORALean.ContSet.Conversion.Float.Operations.Zonotope_to_Interval

@[expose] public section

/-!
# CORA.cpp's steps of `wrapping_free`, in floats

CORA.cpp's `WrappingFreeSteps` (CORA's `priv_reach_wrappingfree.m` [1]), every operation in its
order, so that a run at the round-to-nearest scalar is CORA.cpp's bit for bit. Without an input
the first step's enclosure `R₀ = conv(X₀, e^{AΔt} X₀) + F X₀` is mapped by `e^{AkΔt}`, the power
a matrix product of the previous one. With an input the affine solutions are mapped without a
reduction, and the time-varying solution accumulates as a box of the half widths of the images. The
curvature `C_input` of the constant input is mapped with them, not added unmapped to every step as
in CORA (`LinearSys.standardRtiCora_counterexample`).
`e^{AΔt}`, `F` and the input solution of one step are inputs, not computed here.

## Inputs
* `X0` – initial set
* `eAdt` – the matrix exponential `e^{AΔt}`
* `F` – the correction matrix
* `inp` – the input solution of one step `(PU, Pu, Cinput)`, none for no input
* `k` – the number of steps

## Output
* per step the set at its end and the set over it

## References

* [1] [A. Girard, C. Le Guernic and O. Maler. "Efficient Computation of Reachable Sets of Linear
      Time-Invariant Systems with Inputs". Hybrid Systems: Computation and Control,
      2006.](../../../../../references/2006/girard-hscc-lti-inputs.md)
-/

-- Authors:       Claude Sonnet 5.5, Claude Opus 5.6
-- Written:       17-December-2026
-- Last update:   23-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

namespace LinearSys

/-- The identity matrix. -/
@[step_of LinearSys.wrappingFreeStepsFloat]
def step_identityFloat : Mat 𝕋 n n := fun i j => if i = j then one else zero

/-- The affine solutions of the first step: `Htp = e^{AΔt} X + P^u`,
`Hti = conv(X, Htp) + F X + C_input`; the later steps map the curvature `C_input` with it. -/
@[step_of LinearSys.wrappingFreeStepsFloat]
def step_affineFirstFloat (X : Zonotope (Vec 𝕋 n)) (eAdt : Mat 𝕋 n n)
    (F : Interval (Mat 𝕋 n n)) (Pu : Vec 𝕋 n) (Cinput : Zonotope (Vec 𝕋 n)) :
    Zonotope (Vec 𝕋 n) × Zonotope (Vec 𝕋 n) :=
  let Htp := Plus.plus (Mtimes.mtimes (ContSet := 𝒵[𝕋]) eAdt X) (Zonotope.point Pu)
  (Htp, Plus.plus (Plus.plus (LinComb.linComb X Htp)
    (Mtimes.mtimes (𝕄 := ℐ[𝕋]) (ContSet := 𝒵[𝕋]) F X)) Cinput)

/-- The matrix product, each entry summed from the last term: `a₀b₀ + (a₁b₁ + (… + 0))`. -/
@[step_of LinearSys.wrappingFreeStepsFloat]
def step_matMulFloat (A B : Mat 𝕋 n n) : Mat 𝕋 n n := fun i j =>
  (List.finRange n).foldr (fun q acc => addUp (mulUp (A i q) (B q j)) acc) zero

/-- The box `[-r, r]` as a zonotope: the center `0` and the generators `diag r`. -/
@[step_of LinearSys.wrappingFreeStepsFloat]
def step_boxFloat (r : Vec 𝕋 n) : Zonotope (Vec 𝕋 n) where
  h := n
  c := fun _ => zero
  G := fun j i => if i = j then r i else zero
  I_error := ⟨fun _ => zero, fun _ => zero⟩

/-- Half the width of the box of a zonotope. -/
@[step_of LinearSys.wrappingFreeStepsFloat]
def step_halfWidthFloat (Z : Zonotope (Vec 𝕋 n)) : Vec 𝕋 n := fun i =>
  half (subUp (Z.interval.sup i) (Z.interval.inf i))

/-- The steps without an input: `R₀` mapped by the powers of `e^{AΔt}`, `k` steps from `e^{AΔt}`
to the power `P` that the step starts from. -/
@[step_of LinearSys.wrappingFreeStepsFloat]
def step_runFreeFloat (X0 R0 : Zonotope (Vec 𝕋 n)) (eAdt : Mat 𝕋 n n) :
    ℕ → Mat 𝕋 n n → List (Zonotope (Vec 𝕋 n) × Zonotope (Vec 𝕋 n))
  | 0, _ => []
  | m + 1, P =>
    let P' := step_matMulFloat P eAdt
    (Mtimes.mtimes (ContSet := 𝒵[𝕋]) P' X0, Mtimes.mtimes (ContSet := 𝒵[𝕋]) P R0) ::
      step_runFreeFloat X0 R0 eAdt m P'

/-- The steps with an input after the first: the affine solutions `(Htp, Hti)` mapped and
shifted, the images of the input solution `PUnext` and their half widths added to `rad`. -/
@[step_of LinearSys.wrappingFreeStepsFloat]
def step_runInputFloat (eAdt : Mat 𝕋 n n) (Pu : Vec 𝕋 n) :
    ℕ → Zonotope (Vec 𝕋 n) → Zonotope (Vec 𝕋 n) → Zonotope (Vec 𝕋 n) → Vec 𝕋 n →
    List (Zonotope (Vec 𝕋 n) × Zonotope (Vec 𝕋 n))
  | 0, _, _, _, _ => []
  | m + 1, Htp, Hti, PUnext, rad =>
    let Hti' := Plus.plus (Mtimes.mtimes (ContSet := 𝒵[𝕋]) eAdt Hti) (Zonotope.point Pu)
    let Htp' := Plus.plus (Mtimes.mtimes (ContSet := 𝒵[𝕋]) eAdt Htp) (Zonotope.point Pu)
    let PUnext' := Mtimes.mtimes (ContSet := 𝒵[𝕋]) eAdt PUnext
    let rad' : Vec 𝕋 n := fun i => addUp (rad i) (step_halfWidthFloat PUnext' i)
    let PU := step_boxFloat rad'
    (Plus.plus Htp' PU, Plus.plus Hti' PU) ::
      step_runInputFloat eAdt Pu m Htp' Hti' PUnext' rad'

end LinearSys


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The sets at the ends of the `k` steps and over them. -/
def LinearSys.wrappingFreeStepsFloat (X0 : Zonotope (Vec 𝕋 n)) (eAdt : Mat 𝕋 n n)
    (F : Interval (Mat 𝕋 n n))
    (inp : Option (Zonotope (Vec 𝕋 n) × Vec 𝕋 n × Zonotope (Vec 𝕋 n))) (k : ℕ) :
    List (Zonotope (Vec 𝕋 n) × Zonotope (Vec 𝕋 n)) :=
  match inp with
  | none =>
    let R0 := Plus.plus (LinComb.linComb X0 (Mtimes.mtimes (ContSet := 𝒵[𝕋]) eAdt X0))
      (Mtimes.mtimes (𝕄 := ℐ[𝕋]) (ContSet := 𝒵[𝕋]) F X0)
    LinearSys.step_runFreeFloat X0 R0 eAdt k (LinearSys.step_identityFloat (𝕋 := 𝕋))
  | some (PU, Pu, Cinput) =>
    let X := Mtimes.mtimes (ContSet := 𝒵[𝕋]) (LinearSys.step_identityFloat (𝕋 := 𝕋)) X0
    let H := LinearSys.step_affineFirstFloat X eAdt F Pu Cinput
    match k with
    | 0 => []
    | m + 1 =>
      (Plus.plus H.1 PU, Plus.plus H.2 PU) ::
        LinearSys.step_runInputFloat eAdt Pu m H.1 H.2 PU (LinearSys.step_halfWidthFloat PU)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
