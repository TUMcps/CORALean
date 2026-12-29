module

public import Mathlib.Algebra.Order.Ring.Rat
public import CORALean.Global.StepOf

@[expose] public section

/-!
# A linear program solved over ℚ

The least `cᵀy` over `y ≥ 0` with `M y = t`, by the simplex method on the whole tableau in two
phases: the column that lowers the cost the most per unit enters, of the rows that limit it the one
of the least unknown leaves. After `fuel` steps of the second phase the point reached is returned.
Untrusted: a caller checks the result.

## Inputs
* `M` – the matrix by rows, a missing entry `0`
* `t` – the right-hand side
* `c` – the cost, an entry per unknown
* `fuel` – the most steps of a phase

## Output
* the unknowns, none if no point is found
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

namespace LinProg


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- A tableau: its rows, each with the unknown it is solved for, the right-hand side last; the
artificial unknowns come after the `n` others. -/
@[step_of simplexQ]
structure step_Tableau where
  /-- The rows. -/
  rows : Array (Array ℚ)
  /-- The unknown of each row. -/
  basis : Array ℕ

/-- The tableau solved for the unknown `k` in row `p`. -/
@[step_of simplexQ]
def step_pivot (T : step_Tableau) (p k : ℕ) : step_Tableau :=
  let pivot := T.rows.getD p #[]
  let pivot := pivot.map (· / pivot.getD k 1)
  { rows := T.rows.mapIdx fun i row =>
      if i = p then pivot else
        let f := row.getD k 0
        if f = 0 then row else (row.zip pivot).map fun (a, b) => a - f * b
    basis := T.basis.set! p k }

/-- One step for the cost `c` of all unknowns: the best of the `n` that improve enters; none
improves, or nothing limits it: none. An artificial unknown that is left at zero goes first. -/
@[step_of simplexQ]
def step_improve (n : ℕ) (c : ℕ → ℚ) (T : step_Tableau) : Option step_Tableau := do
  let rows := List.range T.rows.size
  let at_ := fun (i k : ℕ) => (T.rows.getD i #[]).getD k 0
  let rhs := fun (i : ℕ) => (T.rows.getD i #[]).back?.getD 0
  let reduced := fun (k : ℕ) => c k - (rows.map fun i => c (T.basis.getD i 0) * at_ i k).sum
  let k ← ((List.range n).map fun k => (k, reduced k)).foldl (init := none) fun best p =>
    if p.2 < (best.elim 0 fun (b : ℕ × ℚ) => b.2) then some p else best
  let k := k.1
  let left := rows.find? fun i => n ≤ T.basis.getD i 0 && rhs i = 0 && at_ i k ≠ 0
  let least := rows.foldl (init := none) fun best i =>
    if at_ i k ≤ 0 then best else match best with
      | none => some i
      | some b =>
        let d := rhs i * at_ b k - rhs b * at_ i k
        if d < 0 ∨ d = 0 ∧ T.basis.getD i 0 < T.basis.getD b 0 then some i else some b
  pure (step_pivot T (← left.orElse fun _ => least) k)

/-- Steps until none improves, at most `fuel`. -/
@[step_of simplexQ]
def step_run (n : ℕ) (c : ℕ → ℚ) : ℕ → step_Tableau → step_Tableau
  | 0, T => T
  | fuel + 1, T => match step_improve n c T with
    | some T => step_run n c fuel T
    | none => T


-- =====================================  MAIN DEFINITION  ====================================== --

def simplexQ (M : Array (Array ℚ)) (t c : Array ℚ) (fuel : ℕ) : Option (Array ℚ) :=
  let n := c.size
  let m := M.size
  -- 1. nonnegative right-hand sides, an artificial unknown per row
  let start : step_Tableau :=
    { rows := (List.range m).toArray.map fun i =>
        let s : ℚ := if t.getD i 0 < 0 then -1 else 1
        ((List.range n).toArray.map fun k => s * (M.getD i #[]).getD k 0) ++
          ((List.range m).toArray.map fun l => if l = i then (1 : ℚ) else 0) |>.push
            (s * t.getD i 0)
      basis := (List.range m).toArray.map (n + ·) }
  -- 2. the artificial unknowns to zero, if there is a point
  let T := step_run n (fun k => if n ≤ k then 1 else 0) fuel start
  if (List.range m).any fun i => n ≤ T.basis.getD i 0 && (T.rows.getD i #[]).back?.getD 0 ≠ 0
  then none else
  -- 3. the least cost
  let T := step_run n (fun k => c.getD k 0) fuel T
  some ((List.range m).foldl (fun y i =>
    let k := T.basis.getD i 0
    if k < n then y.set! k ((T.rows.getD i #[]).back?.getD 0) else y) (Array.replicate n 0))

end LinProg

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
