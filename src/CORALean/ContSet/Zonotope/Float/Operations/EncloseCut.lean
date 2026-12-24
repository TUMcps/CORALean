module

public import CORALean.ContSet.Zonotope.Float.Operations.LinComb
public import CORALean.ContSet.Zonotope.Float.Operations.Materialise
public import CORALean.Global.StepOf

@[expose] public section

/-!
# The enclosure of two zonotopes with CORA.cpp's order of generators

`Zonotope.linComb` with the longer zonotope first (the first on a tie), its generators in the order
of CORA.cpp's `enclose`: the half sums of the pairs, half the distance of the centers, the half
differences, the rest of the longer one. The order decides which generators a later reduction
keeps. The roundings are in the error box, `0` at round-to-nearest.

## Inputs
* `Z₁` – first zonotope
* `Z₂` – second zonotope

## Output
* zonotope around both
-/

-- Authors:       Claude Opus 5.5, Claude Opus 5.6
-- Written:       17-December-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- Where `Zonotope.linComb` of `l` and `s ≤ l` generators has the generator `j` of CORA.cpp. -/
@[step_of Zonotope.encloseCut]
def Zonotope.step_encloseIndex (l s : ℕ) (j : Fin (l + s + 1)) (_ : s ≤ l) : Fin (l + s + 1) :=
  if h1 : (j : ℕ) < s then j
  else if (j : ℕ) = s then ⟨l + s, by omega⟩
  else if h2 : (j : ℕ) ≤ 2 * s then ⟨l + (j - s - 1), by omega⟩
  else ⟨j - s - 1, by omega⟩

/-- `Zonotope.linComb` of a longer and a shorter zonotope, the generators reordered. -/
@[step_of Zonotope.encloseCut]
def Zonotope.step_encloseOrdered (L S : Zonotope (Vec 𝕋 n)) (h : S.h ≤ L.h) : Zonotope (Vec 𝕋 n) :=
  { L.linComb S with G := fun j => (L.linComb S).G (Zonotope.step_encloseIndex L.h S.h j h) }


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The enclosure of both, the longer zonotope first. -/
def Zonotope.encloseCut (Z₁ Z₂ : Zonotope (Vec 𝕋 n)) : Zonotope (Vec 𝕋 n) :=
  if h : Z₂.h ≤ Z₁.h then (Zonotope.step_encloseOrdered Z₁ Z₂ h).materialise
  else (Zonotope.step_encloseOrdered Z₂ Z₁ (Nat.le_of_not_le h)).materialise

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
