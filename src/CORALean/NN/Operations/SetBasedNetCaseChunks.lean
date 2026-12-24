module

public import CORALean.Global.StepOf
public import Mathlib.Data.List.Range

@[expose] public section

/-!
# The cases in chunks

CORA.cpp's `aux_chunk_cases`: the cases in their order, a new chunk where the last one has rows and
would exceed the most. A case with more rows than that has a chunk of its own.

## Inputs
* `rows` – rows of the polytopes of a case
* `most` – most rows of a chunk
* `C` – number of cases

## Output
* the cases of every chunk
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- One more case of `rows c` rows: into the last chunk, or into a new one. -/
@[step_of SetBasedNet.caseChunks]
def SetBasedNet.step_chunk (rows : ℕ → ℕ) (most : ℕ) (s : List (List ℕ) × List ℕ × ℕ) (c : ℕ) :
    List (List ℕ) × List ℕ × ℕ :=
  if 0 < s.2.2 ∧ most < s.2.2 + rows c then (s.2.1.reverse :: s.1, [c], rows c)
  else (s.1, c :: s.2.1, s.2.2 + rows c)


-- =====================================  MAIN DEFINITION  ====================================== --

def SetBasedNet.caseChunks (rows : ℕ → ℕ) (most C : ℕ) : List (List ℕ) :=
  -- the chunks before, the last one and its rows, each in reverse
  let run := (List.range C).foldl (step_chunk rows most) ([], [], 0)
  (run.2.1.reverse :: run.1).reverse

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
