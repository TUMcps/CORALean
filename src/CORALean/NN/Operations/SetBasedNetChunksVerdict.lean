module

public import CORALean.NN.Definitions.CrownBab
public import Mathlib.Data.List.FinRange

@[expose] public section

/-!
# The answer of a branch and bound that runs chunk by chunk

CORA.cpp's `priv_verify_chunks` verifies a property of many cases in parts. The first part that is
not verified gives the answer. If all are, the answer is `verified` only if the parts hold every
case; the code has them from `SetBasedNet.caseChunks`, which does.

## Inputs
* `count` – number of cases
* `chunks` – per part its cases and its answer, in their order

## Output
* the answer for the whole property
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {α : Type}


-- =====================================  MAIN DEFINITION  ====================================== --

def SetBasedNet.chunksVerdict (count : ℕ) (chunks : List (List ℕ × CrownBab.Verdict α)) :
    CrownBab.Verdict α :=
  match chunks.find? fun c => c.2 matches .falsified _ | .unknown with
  | some c => c.2
  | none =>
    if (chunks.all fun c => c.1.all (· < count)) &&
        (List.range count).all fun i => chunks.any fun c => c.1.contains i then .verified
    else .unknown

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
