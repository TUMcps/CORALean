module

public import CORALean.ContSet.Interval.Float.Operations.Basic
public import CORALean.ContSet.Zonotope.Float.Operations.Basic

@[expose] public section

/-!
# `Zonotope.encloseCut`

CORA.cpp's `Zonotope::enclose` (`enclose.m`) in its order, at one rounding: the set with more
generators (the first on a tie) is cut where the other ends; the generators are half the sums of
the common ones, half the distance of the centers (the longer set's center first), half their
differences (the longer set's first), then the rest of the longer set; the center is half the sum
of the centers. `linComb` is the sound enclosure in another order; this is the order CORA.cpp's
callers (the block enclosure of a partitioned state) see. Each half is a division by 2. The error
intervals are combined as `linComb` combines them; nothing is charged for the roundings.

## Inputs
* `Z₁` – first zonotope
* `Z₂` – second zonotope

## Output
* zonotope in CORA.cpp's generator order
-/

-- Authors:       Claude Opus 5.5
-- Written:       17-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def Zonotope.encloseCut (Z₁ Z₂ : Zonotope (Vec 𝕋 n)) : Zonotope (Vec 𝕋 n) :=
  -- 1. the longer and the shorter list of generators, and half of a sum or difference
  let secondShorter := decide (Z₂.h ≤ Z₁.h)
  let longer := if secondShorter then List.ofFn Z₁.G else List.ofFn Z₂.G
  let shorter := if secondShorter then List.ofFn Z₂.G else List.ofFn Z₁.G
  let two : 𝕋 := addUp one one
  let halfOf := fun (a b : Vec 𝕋 n) (s : Bool) => fun i : Fin n =>
    divUp (addUp (a i) (if s then b i else FloatOps.neg (b i))) two
  -- 2. half the distance of the centers, the longer set's first
  let distance := if secondShorter then halfOf Z₁.c Z₂.c false else halfOf Z₂.c Z₁.c false
  -- 3. the sums and differences of the common generators, the distance, the rest
  let common := (longer.take shorter.length).zip shorter
  let gens := common.map (fun (a, b) => halfOf a b true) ++ [distance] ++
    common.map (fun (a, b) => halfOf a b false) ++ longer.drop shorter.length
  { h := gens.length
    c := halfOf Z₁.c Z₂.c true
    G := fun j => gens.get j
    I_error := Z₁.I_error.linComb Z₂.I_error }

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
