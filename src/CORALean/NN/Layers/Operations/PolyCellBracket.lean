module

public import CORALean.NN.Layers.Definitions.Enclosure
public import CORALean.NN.Layers.Operations.EvalPolySecond
public import CORALean.NN.Layers.Operations.SampleDevLo
public import CORALean.NN.Layers.Operations.SampleDevUp
public import CORALean.Global.StepOf

@[expose] public section

/-!
# A bracket of an activation minus a polynomial over cells

The sound `computeApproxError`: on each cell `g = σ - p` lies between its ends' values, widened by
`(b - a)² / 8` times its curvature, `σ''` over the cell minus `p''` by interval Horner. Any grid;
nothing is a root. `none` where a cell met a NaN.

## Inputs
* `E` – enclosure of `σ` at a point
* `S` – enclosure of `σ''` over a cell
* `c` – coefficients, the constant first
* `N` – number of cells
* `l` – lower end of the range
* `u` – upper end of the range

## Output
* lower and upper bound of `σ - p` over `[l, u]`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float Float.FloatOps Float.SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The cells' borders: `l`, then steps of the width rounded up, held at `u`, then `u`. -/
@[step_of polyCellBracket]
def step_borders (N : ℕ) (l u : 𝕋) : List 𝕋 :=
  let h := divUp (subUp u l) ((fun x => addDown x one)^[max N 1] zero)
  List.iterate (fun x => minimum (addUp x h) u) l (max N 1) ++ [u]

/-- One cell: whether no NaN entered it, and its lower and upper bound. -/
@[step_of polyCellBracket]
def step_cell (E : Enclosure 𝕋) (S : 𝕋 → 𝕋 → Interval 𝕋) (c : Fin (n + 1) → 𝕋) (a b : 𝕋) :
    Bool × 𝕋 × 𝕋 :=
  let P := evalPolySecond c ⟨a, b⟩
  -- the curvature of `σ - p`
  let G : Interval 𝕋 := ⟨subDown (S a b).inf P.sup, subUp (S a b).sup P.inf⟩
  let e := mulUp (mulUp (subUp b a) (subUp b a)) (half (half (half one)))
  let la := sampleDevLo E c a
  let lb := sampleDevLo E c b
  let ha := sampleDevUp E c a
  let hb := sampleDevUp E c b
  -- a NaN is not below itself, and `minimum`, `maximum` could drop it
  ([G.inf, G.sup, la, lb, ha, hb].all fun x => le x x,
    subDown (minimum la lb) (mulUp e (maximum G.sup zero)),
    addUp (maximum ha hb) (mulUp e (maximum (neg G.inf) zero)))


-- =====================================  MAIN DEFINITION  ====================================== --

def polyCellBracket (E : Enclosure 𝕋) (S : 𝕋 → 𝕋 → Interval 𝕋) (c : Fin (n + 1) → 𝕋)
    (N : ℕ) (l u : 𝕋) : Option (𝕋 × 𝕋) :=
  let B := step_borders N l u
  match (B.zip B.tail).map fun p => step_cell E S c p.1 p.2 with
  | [] => none
  | d :: cells =>
    -- no NaN in a cell, then the hull
    if (d :: cells).all fun x => x.1 then
      some (cells.foldr (fun x r => (minimum x.2.1 r.1, maximum x.2.2 r.2)) d.2)
    else none

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
