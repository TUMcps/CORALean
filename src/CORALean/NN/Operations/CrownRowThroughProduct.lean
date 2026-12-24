module

public import CORALean.Global.StepOf
public import CORALean.NN.Definitions.CrownNetFloat
public import CORALean.NN.Layers.Operations.ProductBackward
public import CORALean.NN.Layers.Operations.ProductPlane
public import CORALean.NN.Layers.Operations.ProductPlaneBackward

@[expose] public section

/-!
# A row through a layer of products

CORA.cpp's `priv_backward_lower` at a product: the operands are the last `q + q` entries. Without
slopes the row goes through the transpose of the operands' line (`productBackward`), with them
through the planes that mix the line with McCormick's per product (`productPlane`), above where the
row is negative and below elsewhere. The gap received is charged at the largest product; the entries
carried on keep theirs.

## Inputs
* `l` – the lower bounds of the entries
* `u` – the upper bounds of the entries
* `m` – the slopes of the operands' line
* `bl` – the line's lower offsets
* `bu` – the line's upper offsets
* `w` – the margin of the planes
* `mix` – the share of McCormick's planes per product, empty for the line alone
* `side` – the share of the first of them
* `ρ` – the row on the outputs

## Output
* the row on the entries before the products
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {c q : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The planes below, or with `up` above, at the shares `mix` and `side`. -/
@[step_of CrownRow.throughProduct]
def CrownRow.step_planes (l u m bl bu : Vec 𝕋 (q + q)) (w : 𝕋) (mix side : Array 𝕋) (up : Bool) :
    Vector (𝕋 × 𝕋 × 𝕋) q := Vector.ofFn fun i =>
  let a := Fin.castAdd q i
  let b := Fin.natAdd q i
  productPlane w up (mix.getD i zero) (side.getD i zero) (l a) (u a) (l b) (u b) (m a) (m b)
    (if up then bu a else bl a)


-- =====================================  MAIN DEFINITION  ====================================== --

def CrownRow.throughProduct (l u : Vec 𝕋 (c + (q + q))) (m bl bu : Vec 𝕋 (q + q)) (w : 𝕋)
    (mix side : Array 𝕋) (ρ : CrownRow 𝕋 (c + (q + q))) : CrownRow 𝕋 (c + (q + q)) :=
  let l₂ : Vec 𝕋 (q + q) := fun i => l (Fin.natAdd c i)
  let u₂ : Vec 𝕋 (q + q) := fun i => u (Fin.natAdd c i)
  let Λ : Vec 𝕋 (q + q) := fun i => ρ.row (Fin.natAdd c i)
  -- 1. the row and the constant, by the planes at `mix` and `side` or by the one line
  let (μ, κ) := if mix.isEmpty then productBackward m bl bu l₂ u₂ Λ ρ.const else
    productPlaneBackward (CrownRow.step_planes l₂ u₂ m bl bu w mix side false).get
      (CrownRow.step_planes l₂ u₂ m bl bu w mix side true).get l₂ u₂ Λ ρ.const
  let row : Vector 𝕋 (c + (q + q)) :=
    Vector.ofFn (Fin.addCases (fun i => ρ.row (Fin.castAdd _ i)) μ)
  -- 2. the gap received at the largest product
  let top (i : Fin (q + q)) : 𝕋 := maximum (absolute (l₂ i)) (absolute (u₂ i))
  let s := addUp ρ.slack (sumUp fun i : Fin q => mulUp (ρ.gap (Fin.natAdd c (Fin.castAdd q i)))
    (mulUp (top (Fin.castAdd q i)) (top (Fin.natAdd q i))))
  ⟨fun j => row.get j, Fin.addCases (fun i => ρ.gap (Fin.castAdd _ i)) fun _ => zero, κ, s⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
