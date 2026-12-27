module

public import CORALean.ContSet.Taylm.Float.Operations.ArgMaxIdx
public import CORALean.ContSet.Taylm.Float.Operations.BnbSearch
public import CORALean.ContSet.Taylm.Float.Operations.BoundsMono
public import CORALean.ContSet.Taylm.Float.Operations.HalveFirstWidest
public import CORALean.ContSet.Taylm.Float.Operations.ReexpandMerged
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `Taylm.optBnbAdvAppend`

CORA's `optBnbAdv` in CORA.cpp's order: from the unit box on, the boxes of the largest upper and of
the smallest lower bound, the first of each, are taken out and their halves put at the end, until
neither end of the hull moves by more than `2 ε`. The bounds on a box are the monomial bounds of the
model re-expanded on it.

## Inputs
* `T` – Taylor model
* `ε` – tolerance, absolute
* `fuel` – step budget

## Output
* enclosure of its range, none if the budget runs out
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The bounds on a box: those of the model re-expanded on it, or of the model itself where the box
is not certified to lie in the unit box. -/
@[step_of Taylm.optBnbAdvAppend]
def Taylm.step_reexpBounds (T : Taylm 𝕋 n) (B : Fin n → Interval 𝕋) : Interval 𝕋 :=
  let m := Taylm.boxMid B
  let r := Taylm.boxRad B
  if (List.finRange n).all fun k => le (addUp (absolute (m k)) (absolute (r k))) one then
    (T.reexpandMerged m r).boundsMono
  else T.boundsMono

/-- One step: the two pieces taken out, the halves of the one and then of the other appended. -/
@[step_of Taylm.optBnbAdvAppend]
def Taylm.step_bnbAppend (bnd : (Fin n → Interval 𝕋) → Interval 𝕋)
    (l : List ((Fin n → Interval 𝕋) × Interval 𝕋)) : List ((Fin n → Interval 𝕋) × Interval 𝕋) :=
  let i := Taylm.argMaxIdx (l.map fun p => p.2.sup)
  let j := Taylm.argMaxIdx (l.map fun p => neg p.2.inf)
  ((l.zipIdx.filter fun q => q.2 != i && q.2 != j).map Prod.fst)
    ++ (if i = j then [i] else [i, j]).flatMap fun k =>
      l[k]?.toList.flatMap (Taylm.halveFirstWidest bnd)


-- =====================================  MAIN DEFINITION  ====================================== --

def Taylm.optBnbAdvAppend (T : Taylm 𝕋 n) (ε : 𝕋) (fuel : ℕ) : Option (Interval 𝕋) :=
  -- both ends move by at most `2 ε`
  let stop : Interval 𝕋 → Interval 𝕋 → Bool := fun a b =>
    le (absolute (subUp a.sup b.sup)) (addUp ε ε) && le (absolute (subUp a.inf b.inf)) (addUp ε ε)
  Taylm.bnbSearch (Taylm.step_bnbAppend (T.step_reexpBounds)) stop fuel
    [(fun _ => ⟨neg one, one⟩, T.boundsMono)]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
