module

public import CORALean.Global.Float.Interfaces
public import CORALean.Global.StepOf
public import CORALean.NN.Definitions.CrownNetFloat
public import CORALean.NN.Operations.GatherSlots

@[expose] public section

/-!
# A chain restricted to a window of its neurons

CORA.cpp's net of the windows (`priv_conv_windows`): every layer keeps the entries that its slots
name, in their order, and an empty slot holds zeros. The slots of a layer's inputs must hold every
input that its outputs read, which is checked, so the window computes the values of the whole chain
(`CrownNet.window_traces`).

## Inputs
* `n` – the inputs of the chain
* `k` – its outputs
* `F` – the chain
* `I` – slots of the inputs
* `O` – slots of the outputs of every linear layer

## Output
* the slots of the outputs and the chain between the slots, `none` if an input read is missing
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

omit [SoundFloatArithmetic 𝕋] in
/-- Whether every input that an output slot of the window reads through `W` stands in exactly one
input slot. -/
@[step_of CrownNet.window]
def CrownNet.step_covers {n m : ℕ} (W : Mat 𝕋 m n) (I O : Array (Option ℕ)) : Bool :=
  -- no input twice
  (I.toList.filterMap id).Nodup ∧
    ∀ r ∈ O.toList.filterMap id, ∀ h : r < m, ∀ j : Fin n,
      some j.val ∈ I.toList ∨ (le (W ⟨r, h⟩ j) zero && le zero (W ⟨r, h⟩ j)) = true

omit [SoundFloatArithmetic 𝕋] in


-- =====================================  MAIN DEFINITION  ====================================== --

omit [SoundFloatArithmetic 𝕋] in
def CrownNet.window {n k : ℕ} (F : CrownNet 𝕋 n k) (I : Array (Option ℕ))
    (O : List (Array (Option ℕ))) :
    Option (Σ J : Array (Option ℕ), CrownNet 𝕋 I.size J.size) :=
  match F, O with
  | .nil, _ => some ⟨I, .nil⟩
  | .linear W b rest, J :: O =>
    -- the entries of `W` and `b` at the slots, zero where a slot is empty
    if CrownNet.step_covers W I J then
      (rest.window J O).map fun ⟨K, G⟩ => ⟨K, .linear
        (gatherSlots (fun _ => zero) J fun i => gatherSlots zero I (W i)) (gatherSlots zero J b) G⟩
    else none
  | .linear _ _ _, [] => none
  | .act p l u sl bl su bu rest, O =>
    let at' (v : Vec 𝕋 _) : Vec 𝕋 I.size := gatherSlots zero I v
    (rest.window I O).map fun ⟨K, G⟩ =>
      ⟨K, .act (gatherSlots false I p) (at' l) (at' u) (at' sl) (at' bl) (at' su) (at' bu) G⟩
  | .split m rest, O =>
    (rest.window I O).map fun ⟨K, G⟩ => ⟨K, .split (gatherSlots zero I m) G⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
