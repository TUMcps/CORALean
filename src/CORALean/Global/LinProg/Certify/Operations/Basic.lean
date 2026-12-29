module

public import CORALean.Global.LinProg.Certify.Definitions.IndexedProgram
public import CORALean.Global.LinProg.HalfspaceRows
public import CORALean.Global.LinProg.LinearProgram
public import CORALean.Global.Float.FloatOps
public import CORALean.Global.Float.Interfaces

@[expose] public section

/-!
# `Global/LinProg/Certify/Operations`: small declarations

How the solver reads a program's arrays: its rows, their entries and the finite bounds of its
variables, and how a program over named variables becomes such arrays. One section per declaration,
at most five code lines each; alphabetical, after the sections each one uses (CONTRIBUTING, "Small
declarations").
-/


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --


namespace CORALean

namespace LinProg

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]


-- =======================================  `boxProgram`  ======================================= --
-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The program without a cost of `m` variables in the unit box on the rows `A x = b`. -/
def boxProgram (m : ℕ) (A : Array (Array 𝕋)) (b : Array 𝕋) : LinProg 𝕋 :=
  { n := m, f := #[], Aineq := #[], bineq := #[], Aeq := A.foldl (· ++ ·) #[], beq := b
    lb := Array.replicate m (neg one), ub := Array.replicate m one }


-- ==========================================  `eqAt`  ========================================== --
-- Authors:       Claude Opus 5.5, Claude Sonnet 5.6
-- Written:       21-December-2026
-- Last update:   24-December-2026
-- Reviewed:      ---

/-- The entry `(i, j)` of the equality rows, `zero` where missing. -/
def eqAt (lp : LinProg 𝕋) (i j : ℕ) : 𝕋 := lp.Aeq.getD (i * lp.n + j) zero


-- =========================================  `ineqAt`  ========================================= --
-- Authors:       Claude Opus 5.5
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The entry `(i, j)` of the inequality rows, `zero` where missing. -/
def ineqAt (lp : LinProg 𝕋) (i j : ℕ) : 𝕋 := lp.Aineq.getD (i * lp.n + j) zero


-- =====================================  `isFiniteBound`  ====================================== --
-- Authors:       Claude Opus 5.5
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- Whether `a` is finite: `-∞ < a < ∞` where `1/0` is an infinity; a scalar with a guarantee has
none (`1/0` is not positive there), all its values are finite. -/
def isFiniteBound (a : 𝕋) : Bool :=
  !ltStrict zero (divUp one zero : 𝕋) ||
    (ltStrict (neg (divUp one zero)) a && ltStrict a (divUp one zero))


-- ========================================  `lowerAt`  ========================================= --
-- Authors:       Claude Opus 5.5
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The lower bound of variable `j`, none if `lb` is empty or the entry is not finite. -/
def lowerAt (lp : LinProg 𝕋) (j : ℕ) : Option 𝕋 :=
  if !lp.lb.isEmpty && isFiniteBound (lp.lb.getD j zero) then some (lp.lb.getD j zero) else none


-- =========================================  `rowsEq`  ========================================= --
-- Authors:       Claude Opus 5.5
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The number of equality rows the solver reads: none without `Aeq`. -/
def rowsEq (lp : LinProg 𝕋) : ℕ := if lp.Aeq.isEmpty then 0 else lp.beq.size


-- ========================================  `rowsIneq`  ======================================== --
-- Authors:       Claude Opus 5.5
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The number of inequality rows the solver reads: none without `Aineq`. -/
def rowsIneq (lp : LinProg 𝕋) : ℕ := if lp.Aineq.isEmpty then 0 else lp.bineq.size


-- ========================================  `rowSize`  ========================================= --
-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The magnitude of the largest of the first `n` coefficients of a row, exactly. -/
def rowSize [SoundFloatArithmetic 𝕋] [ToRat 𝕋] (n : ℕ) (a : Array 𝕋) : ℚ :=
  ((List.range n).map fun j => |ToRat.toRat (a.getD j zero)|).foldr max 0


-- ========================================  `upperAt`  ========================================= --
-- Authors:       Claude Opus 5.5
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The upper bound of variable `j`, none if `ub` is empty or the entry is not finite. -/
def upperAt (lp : LinProg 𝕋) (j : ℕ) : Option 𝕋 :=
  if !lp.ub.isEmpty && isFiniteBound (lp.ub.getD j zero) then some (lp.ub.getD j zero) else none

end LinProg

section

variable {𝕋 ι : Type}


-- =================================  `IndexedProgram.inOrder`  ================================= --
-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The values of `f` in the solver's order of the variables of `P`. -/
def IndexedProgram.inOrder {α : Type} (P : IndexedProgram 𝕋 ι) (f : ι → α) : Array α :=
  Array.ofFn fun j => f (P.order j)


-- ==================================  `IndexedProgram.rows`  =================================== --
-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The rows of `P` as arrays. -/
def IndexedProgram.rows (P : IndexedProgram 𝕋 ι) : HalfspaceRows 𝕋 :=
  { n := P.n, A := (P.ineq.map fun r => P.inOrder r.1).toArray, b := (P.ineq.map (·.2)).toArray,
    Ae := (P.eq.map fun r => P.inOrder r.1).toArray, be := (P.eq.map (·.2)).toArray }

end

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
