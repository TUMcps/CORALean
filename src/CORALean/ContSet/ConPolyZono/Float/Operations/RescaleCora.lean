module

public import CORALean.ContSet.ConPolyZono.Float.Operations.Compact
public import CORALean.ContSet.ConPolyZono.Float.Operations.GetSubset

@[expose] public section

/-!
# `ConPolyZono.rescaleCora` over a floating-point scalar

CORA.cpp's `rescale` after its contraction, the contracted domain `[lb, ub]` given in the order of
`ids`: each factor still in the set whose interval is not `[-1, 1]` becomes `cen + rad α`
(`getSubset`, `cen = (ub + lb) · 0.5`, `rad = (ub - lb) · 0.5`), then the set is compacted
before the next factor, the identifiers following the kept factors. Without rows the set is
returned. `ConPolyZono.rescale` (`rescale_outer`) is the sound definition; this one agrees with
CORA.cpp bit for bit at round-to-nearest. No theorem: the result holds the set only when the
domain holds every factor value the constraints allow.

## Inputs
* `cPZ` – constrained polynomial zonotope
* `ids` – the identifiers of its factors
* `lb` – lower ends of the contracted domain, one per identifier
* `ub` – upper ends of the contracted domain, one per identifier

## Output
* the set on the contracted domain, and the identifiers of its factors
-/

-- Authors:       Claude Opus 5.5
-- Written:       15-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- One factor: the set restricted to `[lo, hi]` of factor `t`, then compacted, with the
identifiers of the factors `compact` keeps. -/
@[step_of ConPolyZono.rescaleCora]
def ConPolyZono.step_rescaleCora (S : ConPolyZono 𝕋 (Vec 𝕋 n)) (id : Array ℕ) (t : Fin S.p)
    (lo hi : 𝕋) : ConPolyZono 𝕋 (Vec 𝕋 n) × Array ℕ :=
  -- 1. the factor as `cen + rad α` (times `0.5`: `half` of a subnormal is NaN)
  let R := S.getSubset t (mulUp (addUp hi lo) (half one)) (mulUp (subUp hi lo) (half one))
  -- 2. `compact` up to its last step: the generators, then the rows
  let M := R.compactGens.materialise.compactCons.materialise
  -- 3. the factors some generator or row still reads, and their identifiers
  let used := (List.finRange M.p).filter fun k =>
    (∃ i, Real.ConPolyZono.appendE M.E M.cons.R k i ≠ 0 : Bool)
  (M.compactFactors.materialise, used.toArray.map fun k => id.getD k.val 0)


-- =====================================  MAIN DEFINITION  ====================================== --

/-- CORA.cpp's `rescale` at the contracted domain `[lb, ub]` of the factors `ids`. -/
def ConPolyZono.rescaleCora (cPZ : ConPolyZono 𝕋 (Vec 𝕋 n)) (ids : Array ℕ) (lb ub : Array 𝕋) :
    ConPolyZono 𝕋 (Vec 𝕋 n) × Array ℕ :=
  -- 1. the interval `[-1, 1]` leaves a factor as it is
  let isUnit : 𝕋 → 𝕋 → Bool := fun a b =>
    le a (neg one) && le (neg one) a && le b one && le one b
  -- 2. no constraint row: nothing to contract
  if cPZ.cons.m = 0 then (cPZ, ids)
  else
    -- 3. factor by factor, in the order of `ids`, while it is still a factor of the set
    (List.range ids.size).foldl (fun acc k =>
      let a := lb.getD k zero
      let b := ub.getD k zero
      if isUnit a b then acc
      else match acc.2.findIdx? (· == ids.getD k 0) with
        | some t => if h : t < acc.1.p then ConPolyZono.step_rescaleCora acc.1 acc.2 ⟨t, h⟩ a b
          else acc
        | none => acc) (cPZ, ids)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
