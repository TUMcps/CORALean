module

public import CORALean.Global.Float.RatUp

@[expose] public section

/-!
# CORA.cpp's ranges of the factors of a constrained zonotope by elimination and iteration

CORA.cpp's `rescale(cZ, 'iter')` before the rescaling (CORA's `priv_ksi_iterative.m`), every
operation in its order, so that a call at the round-to-nearest scalar is CORA.cpp's bit for bit.
The constraints `[A b]` are eliminated by Gauss-Jordan with full pivoting: the pivot is the entry
of the largest share of the 1-norm of its row in the block that is left, skipped up to the
tolerance `max(p, m + 1) eps ‖[A b]‖∞`, and the columns are permuted with the pivots. One pass of
interval arithmetic over the eliminated rows then narrows the factors from `[-1, 1]`: factor `j`
of row `i` lies in `(b_i - Σ_{k ≠ j} a_ik [lo_k, hi_k]) / a_ij`, each narrowed factor read at once.

## Inputs
* `p` – the number of constraints
* `m` – the number of factors
* `A` – the constraint matrix, row by row
* `b` – the right-hand side
* `eps` – the machine epsilon

## Output
* the order of the factors, the eliminated `[A b]` row by row and the ranges, or none if a range
  is empty
-/

-- Authors:       Claude Opus 5.5
-- Written:       16-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

namespace ConZonotope.KsiIterative

/-- `std::min` and `std::max`: the first unless the second is strictly beyond it. -/
@[step_of ConZonotope.ksiIterativeFloat]
def step_minFloat (a b : 𝕋) : 𝕋 := if ltStrict b a then b else a

@[step_of ConZonotope.ksiIterativeFloat, inherit_doc step_minFloat]
def step_maxFloat (a b : 𝕋) : 𝕋 := if ltStrict a b then b else a

/-- Whether a value is zero. -/
@[step_of ConZonotope.ksiIterativeFloat]
def step_isZeroFloat (x : 𝕋) : Bool := le x zero && le zero x

/-- `aux_eliminate`: Gauss-Jordan elimination of `[A b]` (`p × (m + 1)`, row by row) with full
pivoting, and the order of the factors. -/
@[step_of ConZonotope.ksiIterativeFloat]
def step_eliminateFloat (p m : ℕ) (A b : Array 𝕋) (eps : 𝕋) : Array 𝕋 × Array ℕ := Id.run do
  let w := m + 1
  -- [A b] and its infinity norm
  let mut M : Array 𝕋 := (Array.range (p * w)).map fun e =>
    let i := e / w
    let k := e % w
    if k < m then A.getD (i * m + k) zero else b.getD i zero
  let normInf := (List.range p).foldl (fun nrm i =>
    let row := (List.range m).foldl (fun s j => addUp s (absolute (A.getD (i * m + j) zero)))
      (absolute (b.getD i zero))
    step_maxFloat nrm row) zero
  let tol := mulUp (mulUp (ratUp ((max p w : ℕ) : ℚ)) eps) normInf
  let mut order := Array.range m
  for i in List.range (min p m) do
    -- the pivot: the entry of the largest share of its row in the block that is left
    let mut best : 𝕋 := zero
    let mut rowBest := i
    let mut colBest := i
    for j in (List.range m).drop i do
      for r in (List.range p).drop i do
        let sum := ((List.range m).drop i).foldl (fun s k => addUp s (absolute (M.getD (r * w + k)
          zero))) zero
        let v := if step_isZeroFloat sum then zero
          else divUp (absolute (M.getD (r * w + j) zero)) sum
        if ltStrict best v then
          best := v
          rowBest := r
          colBest := j
    if le best tol then continue
    -- the pivot row and column swapped into place
    for k in List.range w do
      let x := M.getD (i * w + k) zero
      M := (M.set! (i * w + k) (M.getD (rowBest * w + k) zero)).set! (rowBest * w + k) x
    for r in List.range p do
      let x := M.getD (r * w + i) zero
      M := (M.set! (r * w + i) (M.getD (r * w + colBest) zero)).set! (r * w + colBest) x
    let o := order.getD i 0
    order := (order.set! i (order.getD colBest 0)).set! colBest o
    -- the pivot row scaled to 1 leaves every other row without this column
    let pivot := M.getD (i * w + i) zero
    let scaled := (Array.range w).map fun k =>
      if k < i then zero else divUp (M.getD (i * w + k) zero) pivot
    for r in List.range p do
      let factor := M.getD (r * w + i) zero
      for k in (List.range w).drop i do
        let x := subUp (M.getD (r * w + k) zero) (mulUp factor (scaled.getD k zero))
        M := M.set! (r * w + k) x
    for k in (List.range w).drop i do
      M := M.set! (i * w + k) (scaled.getD k zero)
  return (M, order)

/-- `aux_iterate`: the ranges of the factors by one pass of interval arithmetic over the
eliminated rows; none if a range becomes empty. -/
@[step_of ConZonotope.ksiIterativeFloat]
def step_iterateFloat (M : Array 𝕋) (p m : ℕ) : Option (Array 𝕋 × Array 𝕋) := Id.run do
  let w := m + 1
  let inf : 𝕋 := divUp one zero
  let mut rangeLo := Array.replicate m (neg inf)
  let mut rangeHi := Array.replicate m inf
  let mut lo := Array.replicate m (neg one)
  let mut hi := Array.replicate m one
  for i in List.range p do
    for j in List.range m do
      let a := M.getD (i * w + j) zero
      if step_isZeroFloat a then continue
      -- the other factors of the row in their ranges
      let (sumLo, sumHi) := (List.range m).foldl (fun (sl, sh) k =>
        if k = j then (sl, sh)
        else
          let u := mulUp (M.getD (i * w + k) zero) (lo.getD k zero)
          let v := mulUp (M.getD (i * w + k) zero) (hi.getD k zero)
          (addUp sl (step_minFloat u v), addUp sh (step_maxFloat u v))) (zero, zero)
      let rhs := M.getD (i * w + m) zero
      let u := divUp (subUp rhs sumHi) a
      let v := divUp (subUp rhs sumLo) a
      -- the ranges are intersected; empty means infeasible
      rangeLo := rangeLo.set! j (step_maxFloat (rangeLo.getD j zero) (step_minFloat u v))
      rangeHi := rangeHi.set! j (step_minFloat (rangeHi.getD j zero) (step_maxFloat u v))
      lo := lo.set! j (step_maxFloat (lo.getD j zero) (rangeLo.getD j zero))
      hi := hi.set! j (step_minFloat (hi.getD j zero) (rangeHi.getD j zero))
      if ltStrict (hi.getD j zero) (lo.getD j zero) then return none
  return some (lo, hi)

end ConZonotope.KsiIterative


-- =====================================  MAIN DEFINITION  ====================================== --

/-- CORA.cpp's ranges of the factors for `rescale(cZ, 'iter')`: the eliminated constraints on the
permuted factors and the ranges by interval arithmetic over them; none if a range is empty. -/
def ConZonotope.ksiIterativeFloat (p m : ℕ) (A b : Array 𝕋) (eps : 𝕋) :
    Option (Array ℕ × Array 𝕋 × Array 𝕋 × Array 𝕋) :=
  -- 1. the elimination with full pivoting
  let (M, order) := ConZonotope.KsiIterative.step_eliminateFloat p m A b eps
  -- 2. the ranges by one pass of interval arithmetic
  (ConZonotope.KsiIterative.step_iterateFloat M p m).map fun (lo, hi) => (order, M, lo, hi)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
