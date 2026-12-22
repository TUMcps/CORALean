module

public import CORALean.ContSet.ConZonotope.Float.Operations.Rescale
public import CORALean.Global.Float.RatUp
public import CORALean.ContSet.Interval.Float.Operations.Basic
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `ConZonotope.rescaleIterFloat`: `rescale(cZ, 'iter')` with bounds proven over the constraints

CORA.cpp's `rescale(cZ, 'iter')` eliminates the equality rows and iterates interval arithmetic over
the eliminated rows, which rounding changes. Here the elimination only proposes multipliers `y`
(Gauss-Jordan of `[Ae I]` with CORA.cpp's pivots). Each combination `yᵀ [Ae be]` is formed from
the stored rows in outward rounded intervals, so it holds for every feasible factor vector,
whatever `y`. One pass then narrows the factors from `[-1, 1]` over the combined equality rows and
the halfspace rows, `αⱼ ξⱼ ∈ β - Σ_{k ≠ j} αₖ ξₖ`, and the set is rescaled to the ranges
(`rescale`), its constraints kept. `none` where a range is certified empty.

## Inputs
* `cZ` – float constrained zonotope
* `eps` – machine epsilon of the pivot tolerance

## Output
* the rescaled set, or none where no factor vector is feasible
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n h : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The point box of one scalar. -/
@[step_of ConZonotope.rescaleIterFloat]
def ConZonotope.step_ptBox (a : 𝕋) : Interval (Vec 𝕋 1) := ⟨fun _ => a, fun _ => a⟩

/-- The pivot of the largest share of its row over the factor columns of `[Ae I]`, among the rows
from `i` on and the columns not yet used; `none` up to the tolerance. -/
@[step_of ConZonotope.rescaleIterFloat]
def ConZonotope.step_pivot (M : Array (Array 𝕋)) (used : Array Bool) (i m : ℕ) (tol : 𝕋) :
    Option (ℕ × ℕ) := Id.run do
  let mut best : 𝕋 := zero
  let mut found : Option (ℕ × ℕ) := none
  for j in List.range m do
    if used.getD j false then continue
    for r in (List.range M.size).drop i do
      let row := M.getD r #[]
      let sum := (List.range m).foldl (fun s k =>
        if used.getD k false then s else addUp s (absolute (row.getD k zero))) zero
      let v := if le sum zero then zero else divUp (absolute (row.getD j zero)) sum
      if ltStrict best v then
        best := v
        found := some (r, j)
  if le best tol then return none
  return found

/-- The multipliers: the rows of `I` after Gauss-Jordan elimination of `[Ae I]`. Untrusted, any
multipliers give valid rows. Not the polytope's work (proposal): a certificate of the rows. -/
@[step_of ConZonotope.rescaleIterFloat]
def ConZonotope.step_multipliers (P : HPolytope 𝕋 (Vec 𝕋 h)) (eps : 𝕋) :
    List (Vec 𝕋 P.me) := Id.run do
  let p := P.me
  let w := h + p
  let mut M : Array (Array 𝕋) := (List.finRange p).toArray.map fun r =>
    (List.finRange h).toArray.map (P.Ae r) ++
      (List.finRange p).toArray.map fun s => if r = s then one else zero
  -- the tolerance from the infinity norm of [Ae be]
  let normInf := (List.finRange p).foldl (fun nrm r =>
    let row := (List.finRange h).foldl (fun s j => addUp s (absolute (P.Ae r j)))
      (absolute (P.be r))
    if ltStrict nrm row then row else nrm) zero
  let tol := mulUp (mulUp (ratUp ((max p (h + 1) : ℕ) : ℚ)) eps) normInf
  let mut used := Array.replicate h false
  for i in List.range (min p h) do
    match ConZonotope.step_pivot M used i h tol with
    | none => continue
    | some (r, c) =>
      -- the pivot row to the top, scaled to 1, leaves every other row without this column
      let top := M.getD i #[]
      M := (M.set! i (M.getD r #[])).set! r top
      used := used.set! c true
      let pivot := (M.getD i #[]).getD c zero
      let scaled := (M.getD i #[]).map fun x => divUp x pivot
      for q in List.range p do
        let factor := (M.getD q #[]).getD c zero
        M := M.set! q ((List.range w).toArray.map fun k =>
          subUp ((M.getD q #[]).getD k zero) (mulUp factor (scaled.getD k zero)))
      M := M.set! i scaled
  return (List.range p).map fun r => fun s => (M.getD r #[]).getD (h + s.val) zero

/-- A row of intervals `α` and its right-hand side, the combination `y` of the equality rows.
Not the polytope's work (certificate): the rows are read with their slacks. -/
@[step_of ConZonotope.rescaleIterFloat]
def ConZonotope.step_combination (P : HPolytope 𝕋 (Vec 𝕋 h)) (y : Vec 𝕋 P.me) :
    (Fin h → Interval (Vec 𝕋 1)) × Interval (Vec 𝕋 1) :=
  let sum := fun (f : Fin P.me → Interval (Vec 𝕋 1)) =>
    (List.finRange P.me).foldl (fun s r => Interval.plus s
      (Interval.times (ConZonotope.step_ptBox (y r)) (f r))) (ConZonotope.step_ptBox zero)
  (fun k => sum fun r => ConZonotope.step_ptBox (P.Ae r k),
    sum fun r => ⟨fun _ => subDown (P.be r) (absolute (P.be_error r)),
      fun _ => addUp (P.be r) (absolute (P.be_error r))⟩)

/-- `β - Σ_{k ≠ j} αₖ [lo_k, hi_k]`. -/
@[step_of ConZonotope.rescaleIterFloat]
def ConZonotope.step_rest (α : Fin h → Interval (Vec 𝕋 1)) (β : Interval (Vec 𝕋 1))
    (ξ : Vec 𝕋 h × Vec 𝕋 h) (j : Fin h) : Interval (Vec 𝕋 1) :=
  Interval.minus β (((List.finRange h).filter (· ≠ j)).foldl (fun s k => Interval.plus s
    (Interval.times (α k) ⟨fun _ => ξ.1 k, fun _ => ξ.2 k⟩)) (ConZonotope.step_ptBox zero))

/-- Factor `j` met with the given bounds; `none` where the range is certified empty. -/
@[step_of ConZonotope.rescaleIterFloat]
def ConZonotope.step_meet (ξ : Vec 𝕋 h × Vec 𝕋 h) (j : Fin h) (lo hi : 𝕋) :
    Option (Vec 𝕋 h × Vec 𝕋 h) :=
  let l := maximum (ξ.1 j) lo
  let u := minimum (ξ.2 j) hi
  if ltStrict u l then none else some (Function.update ξ.1 j l, Function.update ξ.2 j u)

/-- Factor `j` narrowed by an equality row, where `αⱼ` excludes zero. -/
@[step_of ConZonotope.rescaleIterFloat]
def ConZonotope.step_narrowEq (α : Fin h → Interval (Vec 𝕋 1)) (β : Interval (Vec 𝕋 1))
    (ξ : Vec 𝕋 h × Vec 𝕋 h) (j : Fin h) : Option (Vec 𝕋 h × Vec 𝕋 h) :=
  if ltStrict zero ((α j).inf 0) || ltStrict ((α j).sup 0) zero then
    let q := (ConZonotope.step_rest α β ξ j).rdivide (α j)
    ConZonotope.step_meet ξ j (q.inf 0) (q.sup 0)
  else some ξ

/-- Factor `j` narrowed on one side by a halfspace row `a x ≤ b`. -/
@[step_of ConZonotope.rescaleIterFloat]
def ConZonotope.step_narrowLe (a : Vec 𝕋 h) (b : 𝕋) (ξ : Vec 𝕋 h × Vec 𝕋 h) (j : Fin h) :
    Option (Vec 𝕋 h × Vec 𝕋 h) :=
  let rest := ConZonotope.step_rest (fun k => ConZonotope.step_ptBox (a k))
    (ConZonotope.step_ptBox b) ξ j
  let q := (ConZonotope.step_ptBox (rest.sup 0)).rdivide (ConZonotope.step_ptBox (a j))
  if ltStrict zero (a j) then ConZonotope.step_meet ξ j (ξ.1 j) (q.sup 0)
  else if ltStrict (a j) zero then ConZonotope.step_meet ξ j (q.inf 0) (ξ.2 j)
  else some ξ

/-- One pass over the combined equality rows and then the halfspace rows. Not the polytope's work
(certificate): it bounds the factors over the rows. -/
@[step_of ConZonotope.rescaleIterFloat]
def ConZonotope.step_bounds (P : HPolytope 𝕋 (Vec 𝕋 h)) (Y : List (Vec 𝕋 P.me)) :
    Option (Vec 𝕋 h × Vec 𝕋 h) := do
  let ξ ← Y.foldlM (fun ξ y =>
    let row := ConZonotope.step_combination P y
    (List.finRange h).foldlM (ConZonotope.step_narrowEq row.1 row.2) ξ)
    ((fun _ => neg one, fun _ => one) : Vec 𝕋 h × Vec 𝕋 h)
  (List.finRange P.m).foldlM (fun ξ i =>
    (List.finRange h).foldlM
      (ConZonotope.step_narrowLe (P.A i) (addUp (P.b i) (absolute (P.b_error i)))) ξ) ξ


-- =====================================  MAIN DEFINITION  ====================================== --

def ConZonotope.rescaleIterFloat (cZ : ConZonotope 𝕋 (Vec 𝕋 n)) (eps : 𝕋) :
    Option (ConZonotope 𝕋 (Vec 𝕋 n)) :=
  (ConZonotope.step_bounds cZ.P (ConZonotope.step_multipliers cZ.P eps)).map fun ξ =>
    cZ.rescale ξ.1 ξ.2

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
