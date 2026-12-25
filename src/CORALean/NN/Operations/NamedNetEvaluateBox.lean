module

public import CORALean.NN.Layers.Operations.GuardedNameRange
public import CORALean.ContSet.Interval.Float.Instances
public import CORALean.ContSet.Interval.Float.Operations.Materialise
public import CORALean.ContSet.Interval.Float.Operations.MulHi
public import CORALean.ContSet.Interval.Float.Operations.MulLo
public import CORALean.Global.StepOf
public import CORALean.NN.Definitions.NamedNetFloat
public import CORALean.NN.Layers.Operations.ActivationNameRange
public import CORALean.NN.Operations.GraphEnvCons

@[expose] public section

/-!
# The outputs of a network on a box

Per layer `z = W x + b`, the products summed as `dotUp` does (the last one first), then the
residuals in turn, then the activation (`ActivationName.range`), every step rounded outward. On a
point it is the network's value at both ends at round to nearest, CORA.cpp's evaluation; at a
guaranteed dtype it holds the exact output (`NamedNet.evaluateBox_encloses`), so it certifies a
counterexample.

## Inputs
* `d` – reduction depth of the elementary functions
* `n` – the inputs
* `k` – the outputs
* `G` – the network
* `X` – box of inputs

## Output
* the box of the outputs, `none` where an exponential has no range
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The range of `M x` on the box `I`, each entry the sum of the products' ranges. -/
@[step_of NamedNet.evaluateBox]
def NamedNet.step_map {m n : ℕ} (M : Mat 𝕋 m n) (I : Interval (Vec 𝕋 n)) : Interval (Vec 𝕋 m) :=
  ⟨fun i => sumDown fun j => Interval.mulLo (M i j) (M i j) (I.inf j) (I.sup j),
   fun i => sumUp fun j => Interval.mulHi (M i j) (M i j) (I.inf j) (I.sup j)⟩

/-- The sum of two boxes, stored. -/
@[step_of NamedNet.evaluateBox]
def NamedNet.step_add {m : ℕ} (I J : Interval (Vec 𝕋 m)) : Interval (Vec 𝕋 m) :=
  Interval.materialise ⟨fun i => addDown (I.inf i) (J.inf i), fun i => addUp (I.sup i) (J.sup i)⟩

/-- The layer's input: the source through `W`, plus `b`, plus each residual in turn. -/
@[step_of NamedNet.evaluateBox]
def NamedNet.step_linear {Γ : List ℕ} {m : ℕ} (L : NamedLayer 𝕋 Γ m)
    (E : GraphEnv ℐ𝒱[𝕋] Γ) : Interval (Vec 𝕋 m) :=
  L.residuals.foldl (fun I r => NamedNet.step_add I (NamedNet.step_map r.R (E r.src)))
    (NamedNet.step_add (NamedNet.step_map L.W (E L.src)) ⟨L.b, L.b⟩)

/-- The product of the halves, `0` in the second one. -/
@[step_of NamedNet.evaluateBox]
def NamedNet.step_product {n : ℕ} (I : Interval (Vec 𝕋 (n + n))) : Interval (Vec 𝕋 (n + n)) :=
  let at' (f : 𝕋 → 𝕋 → 𝕋 → 𝕋 → 𝕋) (i : Fin n) : 𝕋 := f (I.inf (Fin.castAdd n i))
    (I.sup (Fin.castAdd n i)) (I.inf (Fin.natAdd n i)) (I.sup (Fin.natAdd n i))
  Interval.materialise ⟨Fin.addCases (at' Interval.mulLo) fun _ => zero,
    Fin.addCases (at' Interval.mulHi) fun _ => zero⟩

/-- The box of the ranges, stored, or none where a neuron has none. -/
@[step_of NamedNet.evaluateBox]
def NamedNet.step_ranges {m : ℕ} (r : Fin m → Option (Interval 𝕋)) :
    Option (Interval (Vec 𝕋 m)) :=
  let v : Vector (Option (Interval 𝕋)) m := Vector.ofFn r
  if (List.finRange m).all fun i => (v.get i).isSome then
    let J : Vector (Interval 𝕋) m := v.map fun o => o.getD ⟨zero, zero⟩
    some ⟨fun i => (J.get i).inf, fun i => (J.get i).sup⟩
  else none

/-- The activation on the box `I`, one range per neuron, all stored. -/
@[step_of NamedNet.evaluateBox]
def NamedNet.step_activate (d : ℕ) {m : ℕ} (a : NamedAct m) (I : Interval (Vec 𝕋 m)) :
    Option (Interval (Vec 𝕋 m)) :=
  match a, I with
  | .elementwise f, I => NamedNet.step_ranges fun i => (f i).range d (I.inf i) (I.sup i)
  | .product _, I => some (NamedNet.step_product I)
  | .guarded f, I => NamedNet.step_ranges fun i => (f i).range d 60 (I.inf i) (I.sup i)

/-- The layers after the outputs `E`: the last one's box. -/
@[step_of NamedNet.evaluateBox]
def NamedNet.step_run (d : ℕ) {Γ : List ℕ} {k : ℕ} (G : NamedNet 𝕋 Γ k)
    (E : GraphEnv ℐ𝒱[𝕋] Γ) : Option (Interval (Vec 𝕋 k)) :=
  match G with
  | .done => some (E ⟨0, Nat.succ_pos _⟩)
  | .layer L rest =>
    match NamedNet.step_activate d L.act (NamedNet.step_linear L E) with
    | some I => rest.step_run d (GraphEnv.cons (V := ℐ𝒱[𝕋]) I E)
    | none => none


-- =====================================  MAIN DEFINITION  ====================================== --

def NamedNet.evaluateBox (d : ℕ) {n k : ℕ} (G : NamedNet 𝕋 [n] k) (X : Interval (Vec 𝕋 n)) :
    Option (Interval (Vec 𝕋 k)) :=
  G.step_run d (GraphEnv.cons (V := ℐ𝒱[𝕋]) X fun i => i.elim0)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
