module

public import CORALean.Global.LinProg.Certify.Operations.Basic
public import CORALean.Global.LinProg.LinearProgram
public import CORALean.Global.Float.FloatOps
public import CORALean.Global.Float.RatUp

@[expose] public section

/-!
# CORA.cpp's dense linear program solver, a two-phase simplex

CORA.cpp's `linprog_costs` (`linprog.cpp`), every operation in its order, so that a run at the
round-to-nearest scalar is CORA.cpp's run bit for bit. The program becomes `min cᵀy, M y = r,
y ≥ 0` (bounded variables shifted, free ones split, slacks added); phase 1 minimizes the
artificials, phase 2 each cost on the same phase-1 tableau. Dantzig's rule pivots until more than
a hundred degenerate pivots in a row, then Bland's. The tolerances are CORA.cpp's doubles `1e-9`
(pivot, reduced cost), `1e-8` (phase-1 residual), `1e-12` (tie) and `1e-7` (expelling an
artificial). Untrusted, as `Simplex` is: nothing is proved, a caller checks what it returns.

## Inputs
* `lp` – the program
* `costs` – the costs to minimize over its constraints, one result each

## Output
* one `LinProgResult` per cost, or the error CORA.cpp raises: no variable or a lower bound above
  its upper bound (`wrong_value`), a phase that needs more than 200000 pivots (`special_error`)
-/

-- Authors:       Claude Opus 5.5, Claude Sonnet 5.6
-- Written:       16-December-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]

namespace LinProg


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- Infinity. -/
@[step_of linprogFloat]
def step_infFloat : 𝕋 := divUp one zero

/-- The double `m 2^-e`, exactly. -/
@[step_of linprogFloat]
def step_litFloat (m e : ℕ) : 𝕋 := ratUp ((m : ℚ) / 2 ^ e)

/-- `1e-9`, the smallest usable entry of a ratio test and the optimality margin. -/
@[step_of linprogFloat]
def step_pivotTolFloat : 𝕋 := step_litFloat 4835703278458517 82

/-- `1e-8`, the relative phase-1 residual that is feasible. -/
@[step_of linprogFloat]
def step_feasibleTolFloat : 𝕋 := step_litFloat 3022314549036573 78

/-- `1e-12`, the relative gap under which two ratios tie. -/
@[step_of linprogFloat]
def step_tieTolFloat : 𝕋 := step_litFloat 4951760157141521 92

/-- `1e-7`, the entry that lets an artificial leave the basis. -/
@[step_of linprogFloat]
def step_driveTolFloat : 𝕋 := step_litFloat 944473296573929 73

/-- `a == b`, the machine's equality where `le` is its order. -/
@[step_of linprogFloat]
def step_eqFloat (a b : 𝕋) : Bool := le a b && le b a

/-- `std::isfinite`. -/
@[step_of linprogFloat]
def step_isFiniteFloat (a : 𝕋) : Bool := ltStrict (neg step_infFloat) a && ltStrict a step_infFloat

/-- `std::max(a, b)`: `a < b ? b : a`. -/
@[step_of linprogFloat]
def step_max2Float (a b : 𝕋) : 𝕋 := if ltStrict a b then b else a

/-- `std::min(a, b)`: `b < a ? b : a`. -/
@[step_of linprogFloat]
def step_min2Float (a b : 𝕋) : 𝕋 := if ltStrict b a then b else a

/-- Entry `k` of `v`, zero if missing. -/
@[step_of linprogFloat]
def step_atFloat (v : Array 𝕋) (k : ℕ) : 𝕋 := v.getD k zero

/-- The map of each variable to nonnegative ones, their count and the upper bounds of the shifted
ones (column, `ub - lb`); refused if a lower bound exceeds its upper bound. -/
@[step_of linprogFloat]
def step_varMapFloat (lp : LinProg 𝕋) :
    Except String (Array (𝕋 × Option (ℕ × 𝕋) × Option (ℕ × 𝕋)) × ℕ × Array (ℕ × 𝕋)) :=
  (List.range lp.n).foldlM (fun (map, cols, bounds) j => do
    if !lp.lb.isEmpty && !lp.ub.isEmpty && ltStrict (step_atFloat lp.ub j) (step_atFloat lp.lb j)
      then throw "wrong_value: a lower bound exceeds its upper bound"
    -- shifted to its lower bound, else mirrored at its upper one, else split in two
    match lp.lowerAt j, lp.upperAt j with
    | some lo, hi =>
      let bounds := match hi with | some hi => bounds.push (cols, subUp hi lo) | none => bounds
      pure (map.push (lo, some (cols, one), none), cols + 1, bounds)
    | none, some hi => pure (map.push (hi, some (cols, neg one), none), cols + 1, bounds)
    | none, none =>
      pure (map.push (zero, some (cols, one), some (cols + 1, neg one)), cols + 2, bounds))
    (#[], 0, #[])

/-- A constraint row `a` (from offset `off`) in the variables of `map`, in `N` columns, and its
right-hand side `rhs` less the offsets. -/
@[step_of linprogFloat]
def step_fillRowFloat (map : Array (𝕋 × Option (ℕ × 𝕋) × Option (ℕ × 𝕋))) (a : Array 𝕋)
    (off n N : ℕ) (rhs : 𝕋) : Array 𝕋 × 𝕋 :=
  (List.range n).foldl (fun (row, rhs) j =>
    let aj := step_atFloat a (off + j)
    let (o, p₁, p₂) := map.getD j (zero, none, none)
    let add := fun (row : Array 𝕋) (p : Option (ℕ × 𝕋)) => match p with
      | some (c, s) => row.modify c (fun v => addUp v (mulUp aj s))
      | none => row
    (add (add row p₁) p₂, subUp rhs (mulUp aj o))) (Array.replicate N zero, rhs)

/-- The rows of the standard form and their right-hand sides: the inequalities with a slack, the
equalities, then the upper bounds of the shifted variables with a slack each. -/
@[step_of linprogFloat]
def step_standardRowsFloat (lp : LinProg 𝕋) (map : Array (𝕋 × Option (ℕ × 𝕋) × Option (ℕ × 𝕋)))
    (nVar : ℕ) (bounds : Array (ℕ × 𝕋)) : Array (Array 𝕋 × 𝕋) :=
  let mIneq := if lp.Aineq.isEmpty then 0 else lp.bineq.size
  let mEq := if lp.Aeq.isEmpty then 0 else lp.beq.size
  let N := nVar + mIneq + bounds.size
  let ineq := (List.range mIneq).toArray.map fun i =>
    let (row, r) := step_fillRowFloat map lp.Aineq (i * lp.n) lp.n N (step_atFloat lp.bineq i)
    (row.set! (nVar + i) one, r)
  let eq := (List.range mEq).toArray.map fun i =>
    step_fillRowFloat map lp.Aeq (i * lp.n) lp.n N (step_atFloat lp.beq i)
  let bnd := (List.range bounds.size).toArray.map fun b =>
    let (c, u) := bounds.getD b (0, zero)
    (((Array.replicate N zero).set! c one).set! (nVar + mIneq + b) one, u)
  ineq ++ eq ++ bnd

/-- A row with a negative right-hand side multiplied by `-1`, and whether it was. -/
@[step_of linprogFloat]
def step_flipFloat (row : Array 𝕋 × 𝕋) : Array 𝕋 × 𝕋 × Bool :=
  if ltStrict row.2 zero then (row.1.map neg, neg row.2, true) else (row.1, row.2, false)

/-- The slack column (from `nVar` on) with `1` in row `i` and `0` in every other row, the last one
if several: the row starts with it basic. -/
@[step_of linprogFloat]
def step_slackBasisFloat (rows : Array (Array 𝕋)) (i nVar N : ℕ) : Option ℕ :=
  (List.range (N - nVar)).foldl (fun b k =>
    let j := nVar + k
    -- the column of the other rows is read only where the row has its `1`
    if step_eqFloat (step_atFloat (rows.getD i #[]) j) one &&
        (List.range rows.size).all (fun l =>
          l = i || step_eqFloat (step_atFloat (rows.getD l #[]) j) zero) then some j
    else b) none

/-- The pivot on entry `(row, col)` of the tableau `T` of `m` rows of width `W`: the pivot row
divided by the pivot, then every row with an entry in the column less its multiple of it, only at
the nonzero entries of the pivot row, and the column set to zero. -/
@[step_of linprogFloat]
def step_pivotFloat (T : Array 𝕋) (m W row col : ℕ) : Array 𝕋 :=
  let p := step_atFloat T (row * W + col)
  let prow := (List.range W).toArray.map fun j => divUp (step_atFloat T (row * W + j)) p
  let T := (List.range W).foldl (fun T j => T.set! (row * W + j) (step_atFloat prow j)) T
  (List.range m).foldl (fun T i =>
    let f := step_atFloat T (i * W + col)
    if i = row || step_eqFloat f zero then T
    else
      let T := (List.range W).foldl (fun T j =>
        let pj := step_atFloat prow j
        if step_eqFloat pj zero then T else T.modify (i * W + j) (fun v => subUp v (mulUp f pj)))
        T
      T.set! (i * W + col) zero) T

/-- The reduced costs `c_j - c_Bᵀ T[:, j]` of the first `W - 1` columns, row by row in the order of
the rows; a basic variable of cost zero subtracts nothing. -/
@[step_of linprogFloat]
def step_reducedFloat (T : Array 𝕋) (basis : Array ℕ) (m W : ℕ) (cost : Array 𝕋) : Array 𝕋 :=
  (List.range m).foldl (fun red i =>
    let cb := step_atFloat cost (basis.getD i 0)
    if step_eqFloat cb zero then red
    else (List.range (W - 1)).foldl (fun red j =>
      red.modify j (fun r => subUp r (mulUp cb (step_atFloat T (i * W + j))))) red) cost

/-- The entering column: the most negative reduced cost below `-1e-9` (Dantzig), or with `bland`
the first one. -/
@[step_of linprogFloat]
def step_enterFloat (red : Array 𝕋) (allowed : Array Bool) (bland : Bool) : Option ℕ :=
  let neg₀ : 𝕋 := neg step_pivotTolFloat
  ((List.range red.size).foldl (fun (best, enter, done) j =>
    if done || !allowed.getD j false then (best, enter, done)
    else
      let r := step_atFloat red j
      if (if bland then ltStrict r neg₀ else ltStrict r best) then (r, some j, bland)
      else (best, enter, done)) (neg₀, none, false)).2.1

/-- The ratio test in column `q`: the leaving row and the least ratio. Rows whose entry is at most
`1e-9` are skipped; a ratio within `1e-12 (1 + min)` of the least ties, and a tie goes to the
larger entry (with `bland` to the lower basis index). -/
@[step_of linprogFloat]
def step_leaveFloat (T : Array 𝕋) (basis : Array ℕ) (m W q : ℕ) (bland : Bool) :
    Option ℕ × 𝕋 :=
  (List.range m).foldl (fun (leave, minR) i =>
    let a := step_atFloat T (i * W + q)
    if le a step_pivotTolFloat then (leave, minR)
    else
      let ratio := divUp (step_max2Float (step_atFloat T (i * W + (W - 1))) zero) a
      match leave with
      | none => (some i, ratio)
      | some l =>
        let gap := mulUp step_tieTolFloat (addUp one minR)
        if ltStrict ratio (subUp minR gap) then (some i, ratio)
        else if le ratio (addUp minR gap) &&
            (if bland then basis.getD i 0 < basis.getD l 0
             else ltStrict (step_atFloat T (l * W + q)) a) then
          (some i, step_min2Float ratio minR)
        else (leave, minR)) (none, step_infFloat)

/-- Simplex pivots on `T` for `cost` over the `allowed` columns, one per unit of fuel; `stall`
counts the degenerate pivots in a row. The status is `0` (optimal), `1` (unbounded) or `2` (out of
fuel). -/
@[step_of linprogFloat]
def step_runFloat (fuel : ℕ) (T : Array 𝕋) (basis : Array ℕ) (m W : ℕ) (cost : Array 𝕋)
    (allowed : Array Bool) (stall : ℕ) : Array 𝕋 × Array ℕ × ℕ :=
  match fuel with
  | 0 => (T, basis, 2)
  | fuel + 1 =>
    let bland := decide (100 < stall)
    match step_enterFloat (step_reducedFloat T basis m W cost) allowed bland with
    | none => (T, basis, 0)
    | some q =>
      match step_leaveFloat T basis m W q bland with
      | (none, _) => (T, basis, 1)
      | (some r, minR) =>
        let stall := if ltStrict minR step_tieTolFloat then stall + 1 else 0
        step_runFloat fuel (step_pivotFloat T m W r q) (basis.set! r q) m W cost allowed stall

/-- The pivot limit of a phase. -/
@[step_of linprogFloat]
def step_maxPivots : ℕ := 200000

/-- Basic artificials (from column `N` on) at zero leave where a real column has an entry above
`1e-7`, the first such column; a row with none keeps its artificial. -/
@[step_of linprogFloat]
def step_expelFloat (T : Array 𝕋) (basis : Array ℕ) (m W N : ℕ) : Array 𝕋 × Array ℕ :=
  (List.range m).foldl (fun (T, basis) i =>
    if basis.getD i 0 < N then (T, basis)
    else
      match (List.range N).find? fun j =>
        ltStrict step_driveTolFloat (absolute (step_atFloat T (i * W + j))) with
      | none => (T, basis)
      | some j => (step_pivotFloat T m W i j, basis.set! i j)) (T, basis)

/-- The standard form and the tableau after phase 1, with an artificial column for each row that
has no basic slack; infeasible if the artificials stay above `1e-8 max(1, |r|)`. -/
@[step_of linprogFloat]
def step_prepareFloat (lp : LinProg 𝕋) : Except String (LinProgTableau 𝕋) := do
  -- the standard form: its rows, flipped to a nonnegative right-hand side, and their slacks
  let (map, nVar, bounds) ← step_varMapFloat lp
  let raw := step_standardRowsFloat lp map nVar bounds
  let flips := raw.map step_flipFloat
  let rows := flips.map (·.1)
  let m := rows.size
  let N := if m = 0 then nVar else (rows.getD 0 #[]).size
  let slack := (List.range m).toArray.map fun i => step_slackBasisFloat rows i nVar N
  let nArt := (slack.toList.filter Option.isNone).length
  let W := N + nArt + 1
  -- the tableau: each row, its basic column (the slack, else the next artificial), its rhs
  let (T, basis, start, phase1, _) := (List.range m).foldl
    (fun (T, basis, start, phase1, art) i =>
      let rhs := (flips.getD i (#[], zero, false)).2.1
      let row := (rows.getD i #[]) ++ Array.replicate nArt zero ++ #[rhs]
      match slack.getD i none with
      | some b => (T ++ row, basis.push b, start.push b, phase1, art)
      | none =>
        (T ++ row.set! art one, basis.push art, start.push art, phase1.set! art one, art + 1))
    ((#[] : Array 𝕋), (#[] : Array ℕ), (#[] : Array ℕ), Array.replicate (N + nArt) zero, N)
  let tab : LinProgTableau 𝕋 :=
    { map, m, N, W, T, basis, start, flipped := flips.map (·.2.2), feasible := true }
  if nArt = 0 then pure tab
  else
    -- phase 1: the artificials driven to zero over every column
    let (T, basis, status) := step_runFloat step_maxPivots T basis m W phase1
      (Array.replicate (N + nArt) true) 0
    if status = 2 then throw "special_error: the simplex method did not finish (phase 1)"
    let infeasibility := (List.range m).foldl (fun s i =>
      if N ≤ basis.getD i 0 then addUp s (absolute (step_atFloat T (i * W + (W - 1)))) else s) zero
    let scale := (List.range m).foldl (fun s i =>
      step_max2Float s (absolute (flips.getD i (#[], zero, false)).2.1)) one
    if ltStrict (mulUp step_feasibleTolFloat scale) infeasibility then
      pure { tab with T, basis, feasible := false }
    else
      let (T, basis) := step_expelFloat T basis m W N
      pure { tab with T, basis }

/-- What an infeasible program returns: no point, a NaN value, no multipliers. -/
@[step_of linprogFloat]
def step_infeasibleFloat : LinProgResult 𝕋 :=
  { status := .infeasible, x := #[], fval := divUp zero zero, dualIneq := #[], dualEq := #[] }

/-- Phase 2 for the cost `f` on the prepared tableau, then the point, its value and the
multipliers: a row's is `-π` (`+π` if it was flipped), `π = c_Bᵀ B⁻¹` read at its unit column. -/
@[step_of linprogFloat]
def step_optimizeFloat (lp : LinProg 𝕋) (P : LinProgTableau 𝕋) (f : Array 𝕋) :
    Except String (LinProgResult 𝕋) := do
  let width := P.W - 1
  -- the cost of the standard form
  let cost := (List.range lp.n).foldl (fun cost j =>
    let fj := if f.isEmpty then zero else step_atFloat f j
    let (_, p₁, p₂) := P.map.getD j (zero, none, none)
    let add := fun (cost : Array 𝕋) (p : Option (ℕ × 𝕋)) => match p with
      | some (c, s) => cost.modify c (fun v => addUp v (mulUp fj s))
      | none => cost
    add (add cost p₁) p₂) (Array.replicate width zero)
  -- phase 2 over the real columns
  let allowed := (List.range width).toArray.map fun j => decide (j < P.N)
  let (T, basis, status) := step_runFloat step_maxPivots P.T P.basis P.m P.W cost allowed 0
  if status = 2 then throw "special_error: the simplex method did not finish (phase 2)"
  if status = 1 then return { step_infeasibleFloat with status := .unbounded }
  -- back to the original variables, the value summed as they come
  let y := (List.range P.m).foldl (fun y i =>
    y.set! (basis.getD i 0) (step_max2Float (step_atFloat T (i * P.W + (P.W - 1))) zero))
    (Array.replicate width zero)
  let (x, fval) := (List.range lp.n).foldl (fun (x, fval) j =>
    let (o, p₁, p₂) := P.map.getD j (zero, none, none)
    let add := fun (v : 𝕋) (p : Option (ℕ × 𝕋)) => match p with
      | some (c, s) => addUp v (mulUp s (step_atFloat y c))
      | none => v
    let v := add (add o p₁) p₂
    (x.push v, if f.isEmpty then fval else addUp fval (mulUp (step_atFloat f j) v))) (#[], zero)
  -- the multipliers of the constraint rows
  let mIneq := if lp.Aineq.isEmpty then 0 else lp.bineq.size
  let mEq := if lp.Aeq.isEmpty then 0 else lp.beq.size
  let dual := (List.range (mIneq + mEq)).toArray.map fun k =>
    let π := (List.range P.m).foldl (fun s i =>
      addUp s (mulUp (step_atFloat cost (basis.getD i 0))
        (step_atFloat T (i * P.W + P.start.getD k 0)))) zero
    if P.flipped.getD k false then π else neg π
  pure { status := .optimal, x, fval, dualIneq := dual.extract 0 mIneq,
         dualEq := dual.extract mIneq (mIneq + mEq) }

end LinProg


-- =====================================  MAIN DEFINITION  ====================================== --

/-- CORA.cpp's `linprog_costs`: the constraints of `lp` prepared once, then one result per cost. -/
def linprogFloat (lp : LinProg 𝕋) (costs : List (Array 𝕋)) :
    Except String (List (LinProgResult 𝕋)) := do
  -- 1. the program has a variable
  if lp.n = 0 then throw "wrong_value: the program needs at least one variable"
  -- 2. the constraints prepared once for all costs
  let P ← LinProg.step_prepareFloat lp
  -- 3. one result per cost, on the prepared constraints
  costs.mapM fun f => if P.feasible then LinProg.step_optimizeFloat lp P f
    else pure LinProg.step_infeasibleFloat

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
