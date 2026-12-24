module

public import CORALean.NN.Definitions.SetBasedNetBounding
public import CORALean.NN.Definitions.SetBasedNetSlopeOptions
public import CORALean.NN.Operations.ActNetRecord
public import CORALean.NN.Operations.CrownNetStartSlopes
public import CORALean.NN.Operations.SetBasedNetCrownExclusions
public import CORALean.NN.Operations.SetBasedNetBetterRows
public import CORALean.NN.Operations.SetBasedNetExcluded
public import CORALean.NN.Operations.ZonotopeOfRadii
public import CORALean.NN.Operations.CrownBackwardBoundFloat

@[expose] public section

/-!
# CROWN's output bound and slopes for a chain with sigmoid or tanh

CORA.cpp's `aux_optimize` after the zonotope, for the bounding `zonotope-alpha` with `alpha_method`
`"crown"`: with `backward_bound`, for the polytopes that the zonotope leaves open in some box, row
by row the better of its bound and CROWN's backward bound through the lines of the box's forward
pass (`ActNet.record`); then, for a box with a polytope still open, the same with the best of an
ascent of the ReLUs' lower slopes (`SetBasedNet.crownExclusions`), from CROWN's.

## Inputs
* `n` – the inputs of the chain
* `k` – its outputs
* `N` – the chain
* `gens` – the input dimensions with a generator
* `A` – rows of the polytopes
* `b` – offsets of the rows
* `pc` – the case of each polytope
* `margin` – the margin
* `o` – `backward_bound`, the steps of the ascent and Adam's numbers

## Output
* the bounding of a run: per box the lower bounds, the excluded polytopes and the ascent's bounds
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {P K : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def ActNet.crownBounding {n k : ℕ} (N : ActNet 𝕋 n k) (gens : List (Fin n))
    (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ) (margin : 𝕋)
    (o : SetBasedNet.SlopeOptions 𝕋) : SetBasedNet.Bounding 𝕋 n := fun sets =>
  -- 1. the polytopes that the zonotope leaves open in some box
  let open' : Vector Bool P := Vector.ofFn fun p => sets.any fun (_, _, c, lower, _) =>
    !(SetBasedNet.excluded K margin pc lower c).getD p.val true
  sets.map fun (x, r, c, lower, _) =>
    let F := N.record (Zonotope.ofRadii gens x r)
    let x₀ : Vec 𝕋 n := fun j => x.get j
    let r₀ : Vec 𝕋 n := fun j => r.get j
    -- 2. CROWN's backward bound of their rows, where it is better
    let lower := if o.backward then SetBasedNet.betterRows b open'.get
      (fun p i => (F []).backwardBound (A p i) x₀ r₀) lower else lower
    let e := SetBasedNet.excluded K margin pc lower c
    -- 3. the ascent for the polytopes still open
    if o.steps = 0 then (lower, e, []) else
    let closed := SetBasedNet.crownExclusions F (F []).startSlopes A b pc margin o x r c lower e
    (lower, closed.1, closed.2)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
