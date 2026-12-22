module

public import CORALean.ContDynamics.NonlinearSys.Operations.HessCenterTable
public import CORALean.ContSet.Conversion.Float.Operations.PolyZonotope_to_ZonotopeFold
public import CORALean.ContSet.PolyZonotope.Float.Operations.Materialise
public import CORALean.ContSet.PolyZonotope.Float.Operations.QuadMap
public import CORALean.ContSet.PolyZonotope.Float.Operations.ReduceAdaptive
public import CORALean.ContSet.Zonotope.Float.Operations.Basic
public import CORALean.ContSet.Zonotope.Float.Operations.CartProd
public import CORALean.ContSet.Zonotope.Float.Operations.ReduceAdaptive
public import CORALean.ContSet.Zonotope.Float.Instances

@[expose] public section

/-!
# `priv_precompStatError_adaptive` at `'poly'`, in floats

The static error of a step, the part of the linearization error that the start point `δ` alone
decides: `errorStat = reduce(½ quadMap(reduce(Rdelta,'adaptive'), H), 'adaptive')` over the state
block of the Hessians, kept as a polynomial zonotope over the factors of `Rdelta`. `Zdelta` is the
zonotope of `Rdelta` (even columns halved, their shift in the center) reduced and paired with a
zero input. CORA pairs both with `U`; its products with the input vary in time, which the end set's
constant static error does not cover, so they belong to `VerrorDyn`, whose `Zdiff` carries `U`.

## Inputs
* `fm` – float Hessian model
* `xs` – linearization point
* `U` – input zonotope
* `redFactor` – reduction factor
* `p` – square root precision
* `Rdelta` – start set less the linearization point

## Output
* the static error and `Zdelta`
-/

-- Authors:       Claude Sonnet 5.5, Claude Opus 5.6
-- Written:       11-November-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The static error `Vstat` and `Zdelta` of `priv_precompStatError_adaptive` at the states alone:
`reduce(½ quadMap(reduce(Rdelta), Hₓₓ))` and the zonotope of `Rdelta` with a zero input. -/
def NonlinearSys.FloatHessModel.precompStatErrorAdaptiveFloat
    (fm : NonlinearSys.FloatHessModel 𝕋 n m) (xs : Vec 𝕋 n) (U : Zonotope (Vec 𝕋 m))
    (redFactor : 𝕋) (p : ℕ) (Rdelta : PolyZonotope (Vec 𝕋 n)) :
    PolyZonotope (Vec 𝕋 n) × Zonotope (Vec 𝕋 (n + m)) :=
  let rf := sqrtUp p redFactor                                      -- sqrt(options.redFactor)
  let Rred := Rdelta.reduceAdaptive rf p                            -- reduce(Rdelta,'adaptive')
  let Rdz := (Rdelta.zonotopeFold.materialise).reduceAdaptive rf p  -- reduce(zonotope(Rdelta),..)
  let HT := fm.hessCenterTable xs U.c                               -- H at p, evaluated once
  let Qx : Fin n → Mat 𝕋 n n := fun i a b =>                        -- 0.5*H, its state block
    half (((HT.get i).get (Fin.castAdd m a)).get (Fin.castAdd m b))
  let errorSecOrdStat := (PolyZonotope.quadMap Qx Rred).materialise  -- 0.5*quadMap(Rred,H)
  (errorSecOrdStat.reduceAdaptive rf p,                             -- errorStat
    (Rdz.cartProd (Zonotope.origin m)).materialise)                 -- Zdelta

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
