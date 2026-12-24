module

public import CORALean.Global.Float.Interfaces
public import CORALean.Global.StepOf
public import CORALean.NN.Definitions.CrownNetFloat

@[expose] public section

/-!
# Two neurons with the same affine form

Two neurons are the same one where the layers above only pick entries (rows with a single entry `1`
and the bias `0`, a gather) and the layer below that has the same row and bias for both. Only the
stored data is compared: no pass is taken whose rounding could make two forms look equal.

## Inputs
* none

## Output
* whether the two are found to be the same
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

/-- The input that output `i` copies, none if the chain does more than pick entries. -/
@[step_of CrownNet.sameForm]
def CrownNet.step_picked : {n k : ℕ} → CrownNet 𝕋 n k → Fin k → Option (Fin n)
  | _, _, .nil, i => some i
  | n, _, .linear W b rest, i => (step_picked rest i).bind fun s =>
    if ToRat.toRat (b s) = 0 then (List.finRange n).find? fun t =>
      (List.finRange n).all fun j => decide (ToRat.toRat (W s j) = if j = t then 1 else 0)
    else none
  | _, _, .act .., _ => none
  | _, _, .split .., _ => none


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Whether a layer gives both the same row, all layers after it picking entries. -/
def CrownNet.sameForm : {n k : ℕ} → CrownNet 𝕋 n k → Fin k → Fin k → Bool
  | _, _, .nil, i, j => decide (i = j)
  | n, _, .linear W b rest, i, j => rest.sameForm i j ||
    match step_picked rest i, step_picked rest j with
    | some s, some t => decide (ToRat.toRat (b s) = ToRat.toRat (b t)) &&
      (List.finRange n).all fun l => decide (ToRat.toRat (W s l) = ToRat.toRat (W t l))
    | _, _ => false
  | _, _, .act _ _ _ _ _ _ _ rest, i, j => rest.sameForm i j
  | _, _, .split _ rest, i, j => rest.sameForm i j

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
