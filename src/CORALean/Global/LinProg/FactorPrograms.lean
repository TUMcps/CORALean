module

public import CORALean.Global.LinProg.HalfspacePrograms
public import CORALean.Global.LinProg.HostConZonotope

@[expose] public section

/-!
# The linear programs of a constrained zonotope

CORA.cpp's `priv_linear_programs.cpp` of `ConZonotope`: the programs run on the factor polytope
`A x = b` in the unit box (`boxProgramsFloat`); here the affine map `c + G x` is added, in
CORA.cpp's order. The range and the support of a direction `d` read the cost `Gᵀd` and the offset
`dᵀc`, a point of the set is `c + G x`. The set has `n` dimensions, `m` factors and `p`
constraints; `G` is row-major `(n, m)`.

## Inputs
* `Z` – the constrained zonotope on the host
* `d` – a direction (`n` values)

## Output
* the range, the support (value and point), emptiness and the range of every factor
-/

-- Authors:       Claude Sonnet 5.5
-- Written:       17-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]


namespace FactorPrograms


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The cost `Gᵀd` of the function `dᵀ(c + G x)`, the generator part, summed over the rows. -/
@[step_of factorRangeFloat]
def step_costFloat (Z : HostConZonotope 𝕋) (d : Array 𝕋) : Array 𝕋 :=
  (List.range Z.m).toArray.map fun j =>
    (List.range Z.n).foldl (fun f i =>
      addUp f (mulUp (d.getD i zero) ((Z.G.getD i #[]).getD j zero))) zero

/-- The offset `dᵀc` of the function `dᵀ(c + G x)`. -/
@[step_of factorRangeFloat]
def step_offsetFloat (Z : HostConZonotope 𝕋) (d : Array 𝕋) : 𝕋 :=
  (List.range Z.n).foldl (fun s i => addUp s (mulUp (d.getD i zero) (Z.c.getD i zero))) zero

/-- The point `c + G x` of the set for the factors `x`. -/
@[step_of factorSupportFloat]
def step_pointFloat (Z : HostConZonotope 𝕋) (x : Array 𝕋) : Array 𝕋 :=
  (List.range Z.n).toArray.map fun i =>
    (List.range Z.m).foldl (fun s j =>
      addUp s (mulUp ((Z.G.getD i #[]).getD j zero) (x.getD j zero))) (Z.c.getD i zero)


-- =====================================  MAIN DEFINITION  ====================================== --

end FactorPrograms

open FactorPrograms

/-- `ConZonotope::factor_programs`: the programs of the factor polytope `A x = b` in the unit
box. -/
def factorProgramsFloat (Z : HostConZonotope 𝕋) : BoxPrograms 𝕋 :=
  boxProgramsFloat { n := Z.m, A := #[], b := #[], Ae := Z.A, be := Z.b }
    (Array.replicate Z.m (neg one)) (Array.replicate Z.m one)

/-- `priv_range`: the least and the largest value of `dᵀ(c + G x)`, none if no factors exist. -/
def factorRangeFloat (Z : HostConZonotope 𝕋) (d : Array 𝕋) : Except String (Option (𝕋 × 𝕋)) := do
  -- 1. the least and the largest value of dᵀG x over the factors
  let r ← (factorProgramsFloat Z).rangeFloat (step_costFloat Z d)
  -- 2. shifted by the offset dᵀc
  pure (r.map fun (lo, hi) => (addUp (step_offsetFloat Z d) lo, addUp (step_offsetFloat Z d) hi))

/-- `priv_support`: the largest value of `dᵀ(c + G x)` and its point, none if no factors exist. -/
def factorSupportFloat (Z : HostConZonotope 𝕋) (d : Array 𝕋) :
    Except String (Option (𝕋 × Array 𝕋)) := do
  -- 1. the factors that maximize dᵀG x
  let best ← (factorProgramsFloat Z).maximumFloat (step_costFloat Z d)
  -- 2. the value and the point c + G x of the maximizer
  pure (best.map fun m => (addUp (step_offsetFloat Z d) m.value, step_pointFloat Z m.x))

/-- `priv_is_empty`: whether no factor vector satisfies the constraints. -/
def factorIsEmptyFloat (Z : HostConZonotope 𝕋) : Except String Bool :=
  (factorProgramsFloat Z).isEmptyFloat

/-- `priv_factor_ranges`: the least and the largest value of every factor. -/
def factorRangesFloat (Z : HostConZonotope 𝕋) : Except String (Array 𝕋 × Array 𝕋) :=
  (factorProgramsFloat Z).boundsFloat

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
