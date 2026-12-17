module

public import CORALean.ContSet.Zonotope.Float.Zonotope
public import CORALean.Global.Float.FloatOps
public import CORALean.Global.Float.Sqrt
public import CORALean.Global.StepOf
public import Mathlib.Data.List.FinRange

@[expose] public section

/-!
# `Zonotope.reduceUnderApproxSumCora`

CORA.cpp's `Zonotope::reduce_under_approx` with the method `"sum"` (Kochdumper's, the default of
every name but `yang` and `raghuraman`) in its order, so that a run at the round-to-nearest scalar
is CORA.cpp's bit for bit on its lean backend. First `compact("zeros", eps)`: a generator stays if
an entry is not zero and its 2-norm `sqrt(Σ g_i²)` (squares summed to the right from `0`) exceeds
`eps = 2⁻⁵²`. If `ρ n` is below the number left, the generators are sorted by their squared length,
descending and stable; the first `ρ n - 1` stay, and the others, each multiplied by the sign of its
first entry, are summed to the right from `0` into one generator after them. The center and the
error box are copied. Nearest only: no claim that the result lies inside `Z`.

## Inputs
* `Z` – zonotope
* `ρ` – the order, at least 1

## Output
* zonotope with at most `ρ n` generators
-/

-- Authors:       Claude Opus 5.5
-- Written:       17-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The squared length `Σ g_i²` of a generator, summed to the right from `0`. -/
@[step_of Zonotope.reduceUnderApproxSumCora]
def Zonotope.step_lengthSqCora (g : Vec 𝕋 n) : 𝕋 :=
  sumUp fun i => mulUp (g i) (g i)

/-- Whether a generator stays in `compact("zeros", eps)`: an entry is not zero and the 2-norm
exceeds `eps = 2⁻⁵²`. -/
@[step_of Zonotope.reduceUnderApproxSumCora]
def Zonotope.step_keepCora (g : Vec 𝕋 n) : Bool :=
  (List.finRange n).any (fun i => !(le (g i) zero && le zero (g i))) &&
    !(le (sqrtUp 0 (Zonotope.step_lengthSqCora g)) (half^[52] one))

/-- The sign of a float: `1`, `-1`, or `0` for a zero. -/
@[step_of Zonotope.reduceUnderApproxSumCora]
def Zonotope.step_signCora (a : 𝕋) : 𝕋 :=
  if le a zero && le zero a then zero else if le zero a then one else neg one

/-- The generators summed into one, each multiplied by the sign of its first entry, to the right
from `0`. -/
@[step_of Zonotope.reduceUnderApproxSumCora]
def Zonotope.step_mergeCora (small : List (Vec 𝕋 n)) : Vec 𝕋 n := fun i =>
  small.foldr (fun g acc => addUp (mulUp (g i)
    (if h : 0 < n then Zonotope.step_signCora (g ⟨0, h⟩) else zero)) acc) zero

/-- A zonotope of the center, the generators in the list and the error box of `Z`. -/
@[step_of Zonotope.reduceUnderApproxSumCora]
def Zonotope.step_ofListCora (Z : Zonotope (Vec 𝕋 n)) (L : List (Vec 𝕋 n)) :
    Zonotope (Vec 𝕋 n) where
  h := L.length
  c := Z.c
  G := fun j => L.get j
  I_error := Z.I_error


-- =====================================  MAIN DEFINITION  ====================================== --

def Zonotope.reduceUnderApproxSumCora (Z : Zonotope (Vec 𝕋 n)) (ρ : ℕ) : Zonotope (Vec 𝕋 n) :=
  -- 1. the generators of `compact("zeros", eps)`
  let gens := ((List.finRange Z.h).map Z.G).filter Zonotope.step_keepCora
  -- 2. few generators: nothing to reduce
  if ρ * n < gens.length then
    -- 3. the generators by decreasing squared length, equal ones in their order
    let sorted := gens.mergeSort fun a b =>
      le (Zonotope.step_lengthSqCora b) (Zonotope.step_lengthSqCora a)
    -- 4. the first `ρ n - 1` stay, the others become one
    let kept := ρ * n - 1
    Zonotope.step_ofListCora Z (sorted.take kept ++ [Zonotope.step_mergeCora (sorted.drop kept)])
  else Zonotope.step_ofListCora Z gens

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
