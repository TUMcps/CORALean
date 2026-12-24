module

public import Mathlib.Data.Int.Log
public import CORALean.Global.SparseMatrixFloat
public import CORALean.Global.Float.Sqrt
public import CORALean.Global.StepOf

@[expose] public section

/-!
# CORA.cpp's `priv_krylov_scale`: the powers of two that balance the states for Krylov

Osborne's sweeps move the scale `2^e` of a state so as to even the off-diagonal sums of its row and
column; one common factor makes `S` as large as it can be while no row of `C S` is longer than that
of `C`. The exponents are empty where the error bound grows by less than `e` over the horizon,
where nothing moves, where a scaled entry is not exact, or where the growth rate falls by less than
`4`. At the round-to-nearest scalar they are CORA.cpp's. They only steer: every diagonal scaling is
sound (`LinearSys.IsTrajectory.diagScaling`, `LinearSys.inputReach_diagScaling`).

## Inputs
* `A` – the state matrix, a row each
* `vectors` – the start vectors
* `C` – the rows that meet the trajectories
* `horizon` – the time the vectors are followed for

## Output
* the exponents of `S`, empty where no scaling is taken
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]

namespace Krylov


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- `2^k`, exactly within the range of the scalar. -/
@[step_of balanceScaleFloat]
def step_powerOfTwo (k : ℤ) : 𝕋 :=
  if 0 ≤ k then (fun x => addUp x x)^[k.toNat] one else half^[(-k).toNat] one

/-- Whether `x` is finite. -/
@[step_of balanceScaleFloat]
def step_finiteScalar (x : 𝕋) : Bool :=
  let d := addUp x (neg x)
  le d zero && le zero d

/-- The growth rate of the error bounds: the positive part of the bound of the quadratic form. -/
@[step_of balanceScaleFloat]
def step_growthRate (A : Array (Array 𝕋)) : 𝕋 :=
  let n := A.size
  let entries := (List.range n).flatMap fun i => (List.range n).filterMap fun j =>
    let x := (A.getD i #[]).getD j zero
    if le x zero && le zero x then none else some (i, j, x)
  let M := sparseMatrixFloat n n (entries.map (·.1)).toArray (entries.map (·.2.1)).toArray
    (entries.map (·.2.2)).toArray
  maximum zero M.quadBoundUpFloat

/-- The sum of `|M_ij| s_j` over `j ≠ i`, in the order of the columns, zeros of `M` adding
nothing. -/
@[step_of balanceScaleFloat]
def step_offDiagonalSum (row : Array 𝕋) (s : Array 𝕋) (i : ℕ) : 𝕋 :=
  (List.range row.size).foldl (fun sum j =>
    let x := row.getD j zero
    if j = i || (le x zero && le zero x) then sum
    else addUp sum (mulUp (maximum x (neg x)) (s.getD j one))) zero

/-- One sweep over the states: the exponents, and whether one moved. -/
@[step_of balanceScaleFloat]
def step_sweep (A At : Array (Array 𝕋)) (e : Array ℤ) : Array ℤ × Bool :=
  (List.range A.size).foldl (fun (e, moved) i =>
    let s : Array 𝕋 := e.map step_powerOfTwo
    let inverse : Array 𝕋 := e.map fun k => step_powerOfTwo (-k)
    let row := mulUp (step_offDiagonalSum (A.getD i #[]) s i) (inverse.getD i one)
    let column := mulUp (step_offDiagonalSum (At.getD i #[]) inverse i) (s.getD i one)
    let ratio := divUp row column
    -- a sum of zero, NaN or an overflow: the scale stays
    if ToRat.isNaN ratio || le ratio zero || !step_finiteScalar ratio then (e, moved) else
    -- half of `ilogb`, rounded towards zero as in C
    let step := (Int.log 2 (ToRat.toRat ratio)).tdiv 2
    let new := e.getD i 0 + step
    if step ≠ 0 ∧ new.natAbs ≤ 100 then (e.setIfInBounds i new, true) else (e, moved)) (e, false)

/-- The sweeps until one changes nothing, at most `fuel`. -/
@[step_of balanceScaleFloat]
def step_balance (A At : Array (Array 𝕋)) : ℕ → Array ℤ → Array ℤ
  | 0, e => e
  | fuel + 1, e =>
    let (e', moved) := step_sweep A At e
    if moved then step_balance A At fuel e' else e'

/-- The exponents after the common factor: the largest scale `1`, then as many powers of two as no
row of `C S` outgrows its row of `C` by. -/
@[step_of balanceScaleFloat]
def step_commonFactor (C : Array (Array 𝕋)) (e : Array ℤ) : Array ℤ :=
  let largest := e.foldl max (e.getD 0 0)
  let e := e.map (· - largest)
  let longest : 𝕋 := C.foldl (fun longest row =>
    let (before, after) := (List.range row.size).foldl (fun (before, after) j =>
      let x := row.getD j zero
      let y := mulUp x (step_powerOfTwo (e.getD j 0))
      (addUp before (mulUp x x), addUp after (mulUp y y))) (zero, zero)
    let length := sqrtUp 0 (divUp after before)
    -- a NaN, a row of zeros or an overflow, is no length
    if ToRat.isNaN length || le length longest then longest else length) zero
  let room : ℤ :=
    if !le longest zero && le longest one then Int.log 2 (ToRat.toRat (divUp one longest)) else 0
  e.map (· + room)

/-- Whether `x 2^k` is exact: finite, and scaled back it is `x` again. -/
@[step_of balanceScaleFloat]
def step_exactScale (x : 𝕋) (k : ℤ) : Bool :=
  let y := mulUp x (step_powerOfTwo k)
  let back := mulUp y (step_powerOfTwo (-k))
  step_finiteScalar y && le back x && le x back


-- =====================================  MAIN DEFINITION  ====================================== --

/-- CORA.cpp's `priv_krylov_scale`: the exponents of `S`, empty where none is taken. -/
def balanceScaleFloat (A : Array (Array 𝕋)) (vectors C : Array (Array 𝕋)) (horizon : 𝕋) :
    Array ℤ :=
  let n := A.size
  let At : Array (Array 𝕋) := (List.range n).toArray.map fun i =>
    (List.range n).toArray.map fun j => (A.getD j #[]).getD i zero
  -- an error that grows by less than `e` over the horizon is not scaled
  if le (mulUp (step_growthRate A) horizon) one then #[] else
  let e := step_balance A At 20 (Array.replicate n 0)
  if e.all (· = e.getD 0 0) then #[] else
  let e := step_commonFactor C e
  -- the scaled matrix, outputs and vectors must be exact, and the growth rate fall by `4`
  let B : Array (Array 𝕋) := (List.range n).toArray.map fun i => (List.range n).toArray.map fun j =>
    mulUp ((A.getD i #[]).getD j zero) (step_powerOfTwo (e.getD j 0 - e.getD i 0))
  let exactA := (List.range n).all fun i => (List.range n).all fun j =>
    step_exactScale ((A.getD i #[]).getD j zero) (e.getD j 0 - e.getD i 0)
  let exactC := C.all fun row => (List.range row.size).all fun j =>
    step_exactScale (row.getD j zero) (e.getD j 0)
  let exactV := vectors.all fun v => (List.range v.size).all fun j =>
    step_exactScale (v.getD j zero) (-(e.getD j 0))
  let four : 𝕋 := addUp (addUp one one) (addUp one one)
  if exactA && exactC && exactV &&
      le (mulUp (step_growthRate B) four) (step_growthRate A) then e else #[]

end Krylov

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
