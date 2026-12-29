module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.DependentTermsMatZonoFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.ExpIntervalMixedRestFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.InvFactorialBoundsFloat
public import CORALean.ContSet.Conversion.Float.Operations.Zonotope_to_Interval
public import CORALean.ContSet.Interval.Float.Operations.MatMul
public import CORALean.ContSet.Interval.Float.Operations.MaterialiseMat
public import CORALean.ContSet.Zonotope.Float.Operations.MatPlus
public import CORALean.ContSet.Zonotope.Float.Operations.MatSmul
public import CORALean.ContSet.Zonotope.Float.Operations.Powers

@[expose] public section

/-!
# `expmMixed` of a matrix zonotope, as CORA.cpp computes it

CORA's `@matZonotope/expmMixed`: the terms up to order 2 are the dependent terms of `A / r` at
the step `r`, the further powers up to the order `k` are products of matrix zonotopes, and the
rest of the series with the remainder is an interval matrix.

## Inputs
* `C` – center
* `G` – generators
* `r` – step length
* `k` – order of the split
* `η` – order of the series

## Output
* the two parts of the enclosure, `none` if the remainder has no halvings
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n h : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The first part and the rest of the split series; `none` if the remainder has no halvings. -/
def MatExp.expMatZonoMixed (C : Mat 𝕋 n n) (G : Fin h → Mat 𝕋 n n) (r : 𝕋) (k η : ℕ) :
    Option (Zonotope (Mat 𝕋 n n) × Interval (Mat 𝕋 n n)) :=
  let zero' : Interval (Mat 𝕋 n n) := ⟨fun _ _ => zero, fun _ _ => zero⟩
  -- the set, and the dependent terms of the set divided by the step
  let M : Zonotope (Mat 𝕋 n n) := ⟨h, C, G, zero'⟩
  let s := divUp one r
  let out := CORALean.MatExp.dependentTermsMatZonoFloat (fun i j => mulUp (C i j) s)
    (fun g i j => mulUp (G g i j) s) r
  let zSq : Zonotope (Mat 𝕋 n n) := ⟨_, out.1.1, out.1.2, zero'⟩
  let zH : Zonotope (Mat 𝕋 n n) := ⟨_, out.2.1, out.2.2, zero'⟩
  -- the terms of the orders 3 to `k`; `Zonotope.powers M zSq j` is the power of order `j + 2`
  let first := (List.range' 3 (k - 2)).foldl (fun e i => Zonotope.matPlus e
    (Zonotope.matSmul (MatExp.invFactorialBounds i).inf (MatExp.invFactorialBounds i).sup
      (Zonotope.powers M zSq (i - 2)))) zH
  -- the rest, continued from the box of the set times the box of its power of order `k`
  let box := M.matInterval
  let next := (Interval.matMul box (Zonotope.powers M zSq (k - 2)).matInterval).materialiseMat
  (MatExp.expIntervalMixedRest box next k η).map (Prod.mk first)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
