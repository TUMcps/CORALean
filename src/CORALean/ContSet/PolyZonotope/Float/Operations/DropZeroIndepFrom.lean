module

public import CORALean.ContSet.PolyZonotope.Float.PolyZonotope
public import CORALean.Global.StepOf

@[expose] public section

/-!
# Independent generators behind the first ones that are zero, dropped

An activation layer of a network appends one independent generator per neuron, zero where the
relaxation is exact, and CORA appends only the others. `dropZeroIndepFrom s` keeps the first `s`
independent generators in place, which the image of a set shares with the set, and the later ones
that are not certified zero, in their order (`PolyZonotope.Tracks.dropZeroIndepFrom`).

## Inputs
* `s` – number of leading independent generators kept
* `pZ` – polynomial zonotope

## Output
* polynomial zonotope without the zero independent generators from `s` on
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The independent generators from `s` on that are not certified zero. -/
@[step_of PolyZonotope.dropZeroIndepFrom]
def PolyZonotope.step_laterIndep (s : ℕ) (pZ : PolyZonotope (Vec 𝕋 n)) : Array (Fin pZ.q) :=
  (Array.ofFn id).filter fun j => Nat.ble s j.val &&
    !((List.finRange n).all fun i => le (pZ.GI j i) zero && le zero (pZ.GI j i))

/-- The generator at place `k` of the result: one of the first `s`, or a later one. -/
@[step_of PolyZonotope.dropZeroIndepFrom]
def PolyZonotope.step_keptIndep (s : ℕ) (pZ : PolyZonotope (Vec 𝕋 n))
    (ks : Array (Fin pZ.q)) : Fin (min s pZ.q + ks.size) → Fin pZ.q :=
  Fin.addCases (fun j => Fin.castLE (min_le_right s pZ.q) j) fun t => ks[t.val]'t.isLt


-- =====================================  MAIN DEFINITION  ====================================== --

def PolyZonotope.dropZeroIndepFrom (s : ℕ) (pZ : PolyZonotope (Vec 𝕋 n)) :
    PolyZonotope (Vec 𝕋 n) :=
  let ks := pZ.step_laterIndep s
  { pZ with q := min s pZ.q + ks.size, GI := fun k => pZ.GI (pZ.step_keptIndep s ks k) }

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
