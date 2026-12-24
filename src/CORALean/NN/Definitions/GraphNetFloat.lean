module

public import CORALean.NN.Definitions.GraphNet
public import CORALean.NN.Definitions.GraphSlots
public import CORALean.NN.Layers.Definitions.Relaxation
public import CORALean.ContSet.Interval.Float.Interval

@[expose] public section

/-!
# Graph networks in floats

`Real.GraphNet` with float weights, each activation given by what CORA.cpp's `ZonoNet::forward`
computes for it: a `Relaxation`, or `productLine`'s parameters for the product of the halves (`p`
Newton steps, the least scale `τ`, the margins `w₁ q` at `q` generators and `w₂`). `slots` says
which of the layer's errors become generators (CORA.cpp's error slots), the others the error box.
`Images` ties a float network to the exact one with its weights read as reals, each relaxation
enclosing its function and the product's parameters as `productLine_encloses` asks.

-/

-- Authors:       Claude Opus 5.5, Claude Opus 5.6, Claude Sonnet 5.6
-- Written:       23-November-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open SoundFloatArithmetic


-- ========================================  MAIN TYPE  ========================================= --

/-- A residual of a layer with `m` outputs: the earlier output `src` through the map `R`. -/
structure GraphResidual (𝕋 : Type) (Γ : List ℕ) (m : ℕ) where
  src : Fin Γ.length
  R : Mat 𝕋 m (Γ.get src)

/-- The activation of a layer: the identity, one relaxation per neuron, or the product of the
halves; `slots` puts the errors into generators. -/
inductive GraphAct (𝕋 : Type) [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] : ℕ → Type where
  | identity {m : ℕ} : GraphAct 𝕋 m
  | elementwise {m : ℕ} (R : Fin m → Relaxation 𝕋) (slots : GraphSlots 𝕋)
      -- a box of the outputs from the box of the inputs, for a later layer to read
      (image : Option (Interval (Vec 𝕋 m) → Interval (Vec 𝕋 m)) := none)
      -- the boxes of the inputs on which the relaxations are sound
      (dom : Interval (Vec 𝕋 m) → Bool := fun _ => true)
      -- with a share `w`, the inputs' boxes are cut to `widenedImage w` of the source's output box
      (reads : Option 𝕋 := none) : GraphAct 𝕋 m
  | product (n p : ℕ) (τ w₂ : 𝕋) (w₁ : ℕ → 𝕋) (slots : GraphSlots 𝕋) : GraphAct 𝕋 (n + n)

/-- A layer with `m` outputs after the outputs `Γ`: the source `src` through `W`, the bias `b`,
the residuals, and the activation. -/
structure GraphLayer (𝕋 : Type) [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] (Γ : List ℕ) (m : ℕ) where
  src : Fin Γ.length
  W : Mat 𝕋 m (Γ.get src)
  b : Vec 𝕋 m
  residuals : List (GraphResidual 𝕋 Γ m)
  act : GraphAct 𝕋 m

/-- The layers after the outputs `Γ`, the last output of dimension `k`. -/
inductive GraphNet (𝕋 : Type) [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] : List ℕ → ℕ → Type where
  | done {k : ℕ} {Γ : List ℕ} : GraphNet 𝕋 (k :: Γ) k
  | layer {Γ : List ℕ} {m k : ℕ} (L : GraphLayer 𝕋 Γ m) (rest : GraphNet 𝕋 (m :: Γ) k) :
      GraphNet 𝕋 Γ k

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]

/-- The exact activation `a` is what the float one encloses. -/
inductive GraphAct.Images : {m : ℕ} → GraphAct 𝕋 m → Real.GraphAct m → Prop where
  | identity {m : ℕ} : GraphAct.Images (GraphAct.identity (m := m)) Real.GraphAct.identity
  | elementwise {m : ℕ} {R : Fin m → Relaxation 𝕋} {σ : Fin m → ℝ → ℝ} (slots : GraphSlots 𝕋)
      {image : Option (Interval (Vec 𝕋 m) → Interval (Vec 𝕋 m))}
      {dom : Interval (Vec 𝕋 m) → Bool} {reads : Option 𝕋}
      (hreads : ∀ w, reads = some w → 0 ≤ toReal w)
      (h : ∀ I, dom I = true → ∀ i (t : ℝ), toReal (I.inf i) ≤ t → t ≤ toReal (I.sup i) →
        |σ i t - (toReal ((R i).slope (I.inf i) (I.sup i)) * t
          + toReal ((R i).offset (I.inf i) (I.sup i)))|
          ≤ toReal ((R i).error (I.inf i) (I.sup i)))
      (himage : ∀ f, image = some f → ∀ I, dom I = true → ∀ t : Vec ℝ m,
        (∀ i, toReal (I.inf i) ≤ t i ∧ t i ≤ toReal (I.sup i)) →
        (fun i => σ i (t i)) ∈ (f I).toSet) :
      GraphAct.Images (GraphAct.elementwise (m := m) R slots image dom reads)
        (Real.GraphAct.elementwise σ)
  | product {n p : ℕ} {τ w₂ : 𝕋} {w₁ : ℕ → 𝕋} (slots : GraphSlots 𝕋) (hτ : 0 < toReal τ)
      (hw₁ : ∀ q, 0 ≤ toReal (w₁ q)) (hw₂ : 0 ≤ toReal w₂) :
      GraphAct.Images (GraphAct.product n p τ w₂ w₁ slots) (Real.GraphAct.product n)

/-- The layer read as reals, with the exact activation `a`. -/
noncomputable def GraphLayer.toReal {Γ : List ℕ} {m : ℕ} (L : GraphLayer 𝕋 Γ m)
    (a : Real.GraphAct m) : Real.GraphLayer Γ m where
  src := L.src
  W := toRealMat L.W
  b := toRealVec L.b
  residuals := L.residuals.map fun r => ⟨r.src, toRealMat r.R⟩
  act := a

/-- The exact network `R` has `F`'s weights read as reals and activations that `F`'s enclose. -/
inductive GraphNet.Images : {Γ : List ℕ} → {k : ℕ} → GraphNet 𝕋 Γ k → Real.GraphNet Γ k → Prop
  where
  | done {k : ℕ} {Γ : List ℕ} : GraphNet.Images (GraphNet.done (k := k) (Γ := Γ)) Real.GraphNet.done
  | layer {Γ : List ℕ} {m k : ℕ} {L : GraphLayer 𝕋 Γ m} {rest : GraphNet 𝕋 (m :: Γ) k}
      {a : Real.GraphAct m} {R : Real.GraphNet (m :: Γ) k} (ha : L.act.Images a)
      (h : GraphNet.Images rest R) : GraphNet.Images (.layer L rest) (.layer (L.toReal a) R)

/-- An activation whose relaxations are sound on every box. -/
def GraphAct.IsTotal : {m : ℕ} → GraphAct 𝕋 m → Prop
  | _, .elementwise _ _ _ dom _ => ∀ I, dom I = true
  | _, _ => True

/-- A network of activations whose relaxations are sound on every box. -/
def GraphNet.IsTotal : {Γ : List ℕ} → {k : ℕ} → GraphNet 𝕋 Γ k → Prop
  | _, _, .done => True
  | _, _, .layer L rest => L.act.IsTotal ∧ GraphNet.IsTotal rest

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
