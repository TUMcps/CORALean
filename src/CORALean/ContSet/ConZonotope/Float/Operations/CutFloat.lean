module

public import CORALean.Global.Float.FloatOps
public import CORALean.Global.StepOf

@[expose] public section

/-!
# A constrained zonotope cut by a polytope, the rows kept on the factors

CORA.cpp's `ConZonotope::cut`: the rows `a x ≤ r` of the polytope (its halfspaces, then its
equalities and their negations, each offset plus `0`) are carried onto the factors as `C = aᵀG` and
`d = r - aᵀc` (each dot product summed from the last term, then `+ 0 + 0` for the carrying error
and the error interval, both zero). The set keeps its center, generators and constraints. The
set is on the host: `G` has `n` rows of `h` factors.

## Inputs
* `c` – the center (`n`), `G` – the generators (`n` rows of `h`)
* `A`, `b` – the halfspaces, `Ae`, `be` – the equalities of the polytope

## Output
* `C` – the rows on the factors and `d` – their offsets
-/

-- Authors:       Claude Sonnet 5.5
-- Written:       17-December-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]


namespace CutFloat


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The rows `a x ≤ r` of the polytope with its equalities as two halves, the rows of `A` first. -/
@[step_of cutFloat]
def step_rowsFloat (A : Array (Array 𝕋)) (b : Array 𝕋) (Ae : Array (Array 𝕋)) (be : Array 𝕋) :
    Array (Array 𝕋) × Array 𝕋 :=
  (A ++ Ae ++ Ae.map (·.map neg),
    b.map (addUp · zero) ++ be.map (addUp · zero) ++ be.map (fun x => addUp (neg x) zero))

/-- The dot product of `a` and the column `j` of `G`, summed from the last term. -/
@[step_of cutFloat]
def step_dotFloat (a : Array 𝕋) (G : Array (Array 𝕋)) (j : Nat) : 𝕋 :=
  (List.range a.size).reverse.foldl (fun acc l =>
    addUp (mulUp (a.getD l zero) ((G.getD l #[]).getD j zero)) acc) zero


/-- The same dot product with every product and sum rounded down. -/
@[step_of cutFloat]
def step_dotDownFloat (a : Array 𝕋) (G : Array (Array 𝕋)) (j : Nat) : 𝕋 :=
  (List.range a.size).reverse.foldl (fun acc l =>
    addDown (mulDown (a.getD l zero) ((G.getD l #[]).getD j zero)) acc) zero

/-- The bound on the rounding of the row's `C` against factors in `[-1, 1]`: the sum of the gaps
between the two roundings of each entry. -/
@[step_of cutFloat]
def step_slackFloat (a : Array 𝕋) (G : Array (Array 𝕋)) (h : Nat) : 𝕋 :=
  (List.range h).foldl (fun s j =>
    addUp s (addUp (step_dotFloat a G j) (neg (step_dotDownFloat a G j)))) zero


-- =====================================  MAIN DEFINITION  ====================================== --

end CutFloat

open CutFloat

/-- `ConZonotope::cut`: each row onto the factors, the rows `C` and the offsets `d`. -/
def cutFloat (c : Array 𝕋) (G : Array (Array 𝕋)) (h : Nat) (A : Array (Array 𝕋)) (b : Array 𝕋)
    (Ae : Array (Array 𝕋)) (be : Array 𝕋) : Array (Array 𝕋) × Array 𝕋 :=
  -- 1. the constraints as rows
  let (a, r) := step_rowsFloat A b Ae be
  -- 2. each row onto the factors: C = aᵀG, d = r - aᵀc (rounded up) widened by the rounding of C
  let colC := c.map fun x => #[x]
  ((a.map fun row => (List.range h).toArray.map (step_dotFloat row G)),
    (List.range r.size).toArray.map fun i =>
      addUp (addUp (addUp (r.getD i zero) (neg (step_dotDownFloat (a.getD i #[]) colC 0)))
        (step_slackFloat (a.getD i #[]) G h)) zero)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
