module

public import CORALean.NN.Layers.Operations.WidenedImage
public import CORALean.NN.Definitions.GraphNetFloat
public import CORALean.NN.Operations.GraphSlotsErrors
public import CORALean.NN.Layers.Operations.ProductLine
public import CORALean.NN.Layers.Operations.RelaxationBox
public import CORALean.ContSet.Zonotope.Float.Operations.Materialise
public import CORALean.ContSet.Zonotope.Float.Instances
public import CORALean.NN.Operations.GraphEnvCons
public import CORALean.ContSet.Zonotope.Float.Operations.CenterResidual
public import CORALean.ContSet.Zonotope.Float.Operations.Basic
public import CORALean.ContSet.Zonotope.Float.Operations.Point
public import CORALean.ContSet.Zonotope.Float.Operations.Mtimes
public import CORALean.ContSet.Zonotope.Float.Operations.Plus
public import CORALean.ContSet.Interval.Float.Operations.Materialise
public import CORALean.ContSet.Conversion.Float.Operations.Zonotope_to_Interval
public import CORALean.ContSet.Conversion.Float.Operations.Interval_to_Zonotope
public import CORALean.Global.StepOf

@[expose] public section

/-!
# The run of a graph network on a zonotope

CORA.cpp's `ZonoNet::forward` on a graph network: one zonotope per output, all generators a prefix
of one list of factors, an interval center's radii as the error box. Per layer, in CORA.cpp's order:
the source through `W` plus `b`, padded with zero generators (`aux_rows_to`); each residual through
its map (`aux_add_rows`); the layer's box, cut to the image of its source's output box where the
activation reads it (`aux_reads_range`); the activation as "middle and reach" (CORA.cpp's comment),
its errors one generator per neuron (`slots`) or in the error box. The product of the halves takes
its slope `[c_b, c_a]` and its error from `productLine` on the set. No splits or alpha slopes, slots
all or none.

## Inputs
* `k` – the output dimension
* `net` – the network after its input
* `X` – the input set

## Output
* the zonotope of the last output, and whether every layer's box lay where its relaxations are sound
-/

-- Authors:       Claude Opus 5.5, Claude Sonnet 5.6
-- Written:       23-November-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- `Z` with zero generators up to `rows` (CORA.cpp's `aux_rows_to`). -/
@[step_of GraphNet.run]
def GraphNet.step_padRows (Z : Zonotope (Vec 𝕋 n)) (rows : ℕ) : Zonotope (Vec 𝕋 n) where
  h := Z.h + (rows - Z.h)
  c := Z.c
  G := fun j i => if hj : j.1 < Z.h then Z.G ⟨j.1, hj⟩ i else zero
  I_error := Z.I_error

/-- `Z₂`'s generators added to the first ones of `Z₁` (CORA.cpp's `aux_add_rows`), the sums
rounded down with their gaps and `Z₂`'s box in the box: `Zonotope.exactPlus` at `Z₂.h` when
`Z₂.h ≤ Z₁.h`, which a graph network's residual always has. -/
@[step_of GraphNet.run]
def GraphNet.step_addRows (Z₁ Z₂ : Zonotope (Vec 𝕋 n)) : Zonotope (Vec 𝕋 n) :=
  let G := fun (j : Fin Z₁.h) i =>
    if hj : j.1 < Z₂.h then addDown (Z₁.G j i) (Z₂.G ⟨j.1, hj⟩ i) else Z₁.G j i
  let gap : Mat 𝕋 n Z₁.h := fun i j =>
    if hj : j.1 < Z₂.h then subUp (addUp (Z₁.G j i) (Z₂.G ⟨j.1, hj⟩ i))
      (addDown (Z₁.G j i) (Z₂.G ⟨j.1, hj⟩ i)) else zero
  { h := Z₁.h
    c := fun i => addDown (Z₁.c i) (Z₂.c i)
    G := G
    I_error := ((Z₁.I_error.plus Z₂.I_error).plus (Zonotope.centerResidual Z₁.c Z₂.c)).plus
      (Zonotope.generatorError gap) }

/-- The linear part of layer `L` on the outputs `E`, `rows` the factors so far. -/
@[step_of GraphNet.run]
def GraphNet.step_linear {Γ : List ℕ} {m : ℕ} (L : GraphLayer 𝕋 Γ m)
    (E : GraphEnv 𝒵[𝕋] Γ) (rows : ℕ) : Zonotope (Vec 𝕋 m) :=
  -- 1. the source through W, plus b, padded to the factors so far
  let Z := GraphNet.step_padRows ((Zonotope.mtimes L.W (E L.src)).plus
    (Zonotope.point L.b)).materialise rows
  -- 2. the residuals, on the first factors
  L.residuals.foldl (fun Z r =>
    (GraphNet.step_addRows Z (Zonotope.mtimes r.R (E r.src))).materialise) Z

/-- The slope of the product of the halves at the center `c`: `[diag c_b, diag c_a; 0, 0]`. -/
@[step_of GraphNet.run]
def GraphNet.step_productSlope (c : Vec 𝕋 (n + n)) : Mat 𝕋 (n + n) (n + n) :=
  fun i k => Fin.addCases (fun i' => if k = Fin.castAdd n i' then c (Fin.natAdd n i')
    else if k = Fin.natAdd n i' then c (Fin.castAdd n i') else zero) (fun _ => zero) i

/-- The lines of the product of the halves on `Z` (`productLine` per pair, the box radii `ρ`). -/
@[step_of GraphNet.run]
def GraphNet.step_productLines (p : ℕ) (τ w₂ : 𝕋) (w₁ : ℕ → 𝕋) (Z : Zonotope (Vec 𝕋 (n + n))) :
    Fin n → 𝕋 × 𝕋 :=
  let ρ := fun i => maximum (Z.I_error.sup i) (neg (Z.I_error.inf i))
  fun i => productLine p τ (w₁ Z.h) w₂ (Z.c (Fin.castAdd n i)) (Z.c (Fin.natAdd n i))
    (fun j => Z.G j (Fin.castAdd n i)) (fun j => Z.G j (Fin.natAdd n i)) (ρ (Fin.castAdd n i))
    (ρ (Fin.natAdd n i))

/-- The box `[offset - error, offset + error]` of the first half's lines, `0` on the second. -/
@[step_of GraphNet.run]
def GraphNet.step_productBox (line : Fin n → 𝕋 × 𝕋) : Interval (Vec 𝕋 (n + n)) :=
  ⟨Fin.addCases (fun i => subDown (line i).1 (line i).2) (fun _ => zero),
   Fin.addCases (fun i => addUp (line i).1 (line i).2) (fun _ => zero)⟩

/-- The box of the errors on the inputs' box `I`, each neuron's at its own relaxation. -/
@[step_of GraphNet.run]
def GraphNet.step_bands (R : Fin n → Relaxation 𝕋) (I : Interval (Vec 𝕋 n)) :
    Interval (Vec 𝕋 n) :=
  ⟨fun i => ((R i).box I).inf i, fun i => ((R i).box I).sup i⟩

/-- The share by which an activation reads its source's output box, if it does. -/
@[step_of GraphNet.run]
def GraphNet.step_reads : {m : ℕ} → GraphAct 𝕋 m → Option 𝕋
  | _, .elementwise _ _ _ _ reads => reads
  | _, _ => none

/-- The box of the layer's input set `Z`; a layer that reads its source's output box `J` cuts it
to the image of `J`, as CORA.cpp: `l = max(l, lo)`, `u = max(min(u, hi), l)`. -/
@[step_of GraphNet.run]
def GraphNet.step_box {Γ : List ℕ} {m : ℕ} (L : GraphLayer 𝕋 Γ m)
    (J : Option (Interval (Vec 𝕋 (Γ.get L.src)))) (Z : Zonotope (Vec 𝕋 m)) :
    Interval (Vec 𝕋 m) :=
  let I := Z.interval.materialise
  match GraphNet.step_reads L.act, L.residuals.isEmpty, J with
  | some w, true, some J =>
    let V := widenedImage w L.W L.b J.inf J.sup
    let lo := fun i => maximum (I.inf i) (V.inf i)
    (⟨lo, fun i => maximum (minimum (I.sup i) (V.sup i)) (lo i)⟩ : Interval (Vec 𝕋 m)).materialise
  | _, _, _ => I

/-- The output box of an activation on the input box `I`, if it has one. -/
@[step_of GraphNet.run]
def GraphNet.step_image : {m : ℕ} → GraphAct 𝕋 m → Interval (Vec 𝕋 m) →
    Option (Interval (Vec 𝕋 m))
  | _, .elementwise _ _ image _ _, I => image.map fun f => (f I).materialise
  | _, _, _ => none

/-- Whether the relaxations of an activation are sound on the input box `I`. -/
@[step_of GraphNet.run]
def GraphNet.step_dom : {m : ℕ} → GraphAct 𝕋 m → Interval (Vec 𝕋 m) → Bool
  | _, .elementwise _ _ _ dom _, I => dom I
  | _, _, _ => true

/-- The activation on the layer's input set `Z`, its box `I`. -/
@[step_of GraphNet.run]
def GraphNet.step_activate : {m : ℕ} → GraphAct 𝕋 m → Interval (Vec 𝕋 m) →
    Zonotope (Vec 𝕋 m) → Zonotope (Vec 𝕋 m)
  | _, .identity, _, Z => Z
  | _, .elementwise R slots _ _ _, I, Z =>
    -- the slopes and the box of the errors on the box
    let D := diagonalBlock fun i => (R i).slope (I.inf i) (I.sup i)
    ((Zonotope.mtimes D Z).plus
      (GraphSlots.errors slots (GraphNet.step_bands R I).materialise)).materialise
  | _, .product _ p τ w₂ w₁ slots, _, Z =>
    -- the lines from the set itself
    let line := GraphNet.step_productLines p τ w₂ w₁ Z
    let B := (GraphNet.step_productBox line).materialise
    ((Zonotope.mtimes (GraphNet.step_productSlope Z.c) Z).plus
      (GraphSlots.errors slots B)).materialise

/-- The layers after the outputs `E` with their boxes `J`, `rows` the factors so far: the last
output's zonotope, and whether every relaxation was sound on its box. -/
@[step_of GraphNet.run]
def GraphNet.step_run : {Γ : List ℕ} → {k : ℕ} → GraphNet 𝕋 Γ k →
    GraphEnv 𝒵[𝕋] Γ → GraphEnv (fun m => Option (Interval (Vec 𝕋 m))) Γ → ℕ →
    Zonotope (Vec 𝕋 k) × Bool
  | _, _, .done, E, _, _ => (E ⟨0, Nat.succ_pos _⟩, true)
  | _, _, .layer L rest, E, J, rows =>
    let Z := GraphNet.step_linear L E rows
    let I := GraphNet.step_box L (J L.src) Z
    let Y := GraphNet.step_activate L.act I Z
    let next := rest.step_run (GraphEnv.cons Y E)
      (GraphEnv.cons (V := fun m => Option (Interval (Vec 𝕋 m)))
        (GraphNet.step_image L.act I) J) Y.h
    (next.1, GraphNet.step_dom L.act I && next.2)


-- =====================================  MAIN DEFINITION  ====================================== --

def GraphNet.run {k : ℕ} (net : GraphNet 𝕋 [n] k) (X : Zonotope (Vec 𝕋 n)) :
    Zonotope (Vec 𝕋 k) × Bool :=
  net.step_run (GraphEnv.cons X fun i => i.elim0)
    (GraphEnv.cons (V := fun m => Option (Interval (Vec 𝕋 m))) none fun i => i.elim0) X.h

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
