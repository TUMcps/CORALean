module

public import Mathlib.Data.Rat.Defs

@[expose] public section

/-!
# A linear system solved over ℚ

Gauss-Jordan elimination, the first row with a nonzero entry as the pivot of each column, the free
unknowns zero. Untrusted: a caller that relies on the solution checks it.

## Inputs
* `M` – the matrix by rows, a missing entry `0`
* `t` – the right-hand side
* `cols` – the number of unknowns

## Output
* a solution of `M δ = t`, none if the system has none
-/

-- Authors:       Claude Opus 5.5
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

namespace LinProg


-- =====================================  MAIN DEFINITION  ====================================== --

def solveQ (M : Array (Array ℚ)) (t : Array ℚ) (cols : ℕ) : Option (Array ℚ) := Id.run do
  -- the augmented rows, reduced column by column
  let mut rows : Array (Array ℚ) := (List.range M.size).toArray.map fun i =>
    ((List.range cols).toArray.map fun c => (M.getD i #[]).getD c 0).push (t.getD i 0)
  let mut pivots : Array (ℕ × ℕ) := #[]
  for c in List.range cols do
    let r := pivots.size
    match (List.range rows.size).find? (fun k => r ≤ k && (rows.getD k #[]).getD c 0 != 0) with
    | none => pure ()
    | some p =>
      rows := rows.swapIfInBounds r p
      let pr := rows.getD r #[]
      let pr := pr.map (· / pr.getD c 1)
      rows := rows.mapIdx fun i row =>
        if i = r then pr else
          let f := row.getD c 0
          if f = 0 then row else (row.zip pr).map fun (a, b) => a - f * b
      pivots := pivots.push (r, c)
  -- consistent only if every row left without a pivot reads `0 = 0`
  if (List.range rows.size).any (fun i => pivots.size ≤ i && (rows.getD i #[]).getD cols 0 != 0)
  then return none
  return some (pivots.foldl (fun δ (i, c) => δ.set! c ((rows.getD i #[]).getD cols 0))
    (Array.replicate cols 0))

end LinProg

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
