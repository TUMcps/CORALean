module

public import CORALean.Global.Float.FloatOps
public import CORALean.Global.StepOf
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Finset.Basic

@[expose] public section

/-!
# `LinearReset.synchronizeCora`

CORA.cpp's `LinearReset::synchronize` in its order, so that a run at the round-to-nearest scalar is
CORA.cpp's bit for bit on its lean backend: `A`, `B` and `c` start at `0`, the resets are added one
after the other (a reset without an offset adds none), and the identity on `idStates` is added to
`A` last, only if `idStates` is not empty. It is the sum `A = Σ W_i + diag(id)`, `c = Σ w_i` of
`LinearReset.synchronize` in one rounding per addition; `LinearReset.synchronizeFloat` is the
sound form, which rounds each sum in both directions.

## Inputs
* `A` – reset matrices
* `B` – input matrices
* `c` – reset offsets, if any
* `idStates` – states kept by identity

## Output
* the summed matrix, input matrix and offset
-/

-- Authors:       Claude Opus 5.5
-- Written:       17-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {k q n m : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The matrices `M j` added to `0` one after the other, one rounding per addition. -/
@[step_of LinearReset.synchronizeCora]
def LinearReset.step_sumCora {r s : ℕ} (M : Fin k → Fin r → Fin s → 𝕋) : Fin r → Fin s → 𝕋 :=
  (List.finRange k).foldl (fun acc j => fun a b => addUp (acc a b) (M j a b)) fun _ _ => zero


-- =====================================  MAIN DEFINITION  ====================================== --

def LinearReset.synchronizeCora (A : Fin k → Mat 𝕋 q n) (B : Fin k → Mat 𝕋 q m)
    (c : Fin k → Option (Vec 𝕋 q)) (idStates : Finset (Fin q)) :
    Mat 𝕋 q n × Mat 𝕋 q m × Vec 𝕋 q :=
  -- 1. the sums from zero
  let sumA := LinearReset.step_sumCora A
  let sumB := LinearReset.step_sumCora B
  let sumC : Vec 𝕋 q := (List.finRange k).foldl (fun acc j => match c j with
    | some w => fun a => addUp (acc a) (w a)
    | none => acc) fun _ => zero
  -- 2. the identity on the states that no component maps, if there are any
  let withId : Mat 𝕋 q n := if idStates = ∅ then sumA else
    fun a b => addUp (sumA a b) (if a.val = b.val ∧ a ∈ idStates then one else zero)
  (withId, sumB, sumC)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
