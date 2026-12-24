module

public import CORALean.Global.StepOf
public import CORALean.NN.Operations.CrownNetActLayer
public import CORALean.NN.Operations.CrownNetBackwardRow
public import CORALean.NN.Operations.SoftmaxLayerLine

@[expose] public section

/-!
# A row through a softmax layer

CORA.cpp's `priv_backward_lower` at a softmax: where an output has an upper line, the row below zero
goes along it straight to the inputs of the exponentials; the rest goes through the lines of the
reciprocals, the sums and the exponentials.

## Inputs
* `S` – the layer
* `ρ` – the row on the outputs

## Output
* the row on the inputs of the exponentials
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- Per output what the upper line takes of the row, the rest, the offset and the line. -/
@[step_of CrownRow.throughSoftmax]
def SoftmaxLayer.step_taken (S : SoftmaxLayer 𝕋 n m) (Λ : Vec 𝕋 m) :
    Vector (𝕋 × 𝕋 × 𝕋 × Option (𝕋 × 𝕋 × Vec 𝕋 n)) m := Vector.ofFn fun i =>
  match S.line i with
  | some L => (minimum (Λ i) zero, maximum (Λ i) zero, L.1, some L)
  | none => (zero, Λ i, zero, none)


-- =====================================  MAIN DEFINITION  ====================================== --

def CrownRow.throughSoftmax (S : SoftmaxLayer 𝕋 n m) (ρ : CrownRow 𝕋 m) : CrownRow 𝕋 n :=
  -- 1. the upper lines take the part of the row below zero, their offsets go into the constant
  let T := SoftmaxLayer.step_taken S ρ.row
  let κ := addDown ρ.const (dotDown (fun i => (T.get i).1) fun i => (T.get i).2.2.1)
  -- 2. the rest through the reciprocals, the sums and the exponentials
  let ρ₁ := (CrownNet.actLayer S.p' (some S.R') S.l' S.u' #[]).backwardRow
    ⟨fun i => (T.get i).2.1, ρ.gap, κ, ρ.slack⟩
  let ρ₂ := (CrownNet.linear S.W S.b .nil).backwardRow ρ₁
  let ρ₃ := (CrownNet.actLayer S.p (some S.R) S.l S.u #[]).backwardRow ρ₂
  -- 3. the slopes of the lines, `(W^T v) e` with `v = -taken g`, on the exponentials' inputs
  let e : Vec 𝕋 n := ((List.finRange m).findSome? fun i => (T.get i).2.2.2.map (·.2.2)).getD
    fun _ => zero
  let of (mul : 𝕋 → 𝕋 → 𝕋) (dot : Vec 𝕋 m → Vec 𝕋 m → 𝕋) : Vector 𝕋 n :=
    let v : Vector 𝕋 m := Vector.ofFn fun i => match (T.get i).2.2.2 with
      | some L => mul (neg (T.get i).1) L.2.1
      | none => zero
    Vector.ofFn fun t => mul (dot v.get fun i => S.W i t) (e t)
  let lo := of mulDown dotDown
  let up := of mulUp dotUp
  let row := Vector.ofFn fun t => addDown (ρ₃.row t) (lo.get t)
  let gap := Vector.ofFn fun t =>
    addUp (ρ₃.gap t) (subUp (addUp (ρ₃.row t) (up.get t)) (row.get t))
  ⟨fun t => row.get t, fun t => gap.get t, ρ₃.const, ρ₃.slack⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
