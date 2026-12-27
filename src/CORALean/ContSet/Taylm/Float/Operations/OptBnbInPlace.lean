module

public import CORALean.ContSet.Taylm.Float.Operations.ArgMaxIdx
public import CORALean.ContSet.Taylm.Float.Operations.BnbSearch
public import CORALean.ContSet.Taylm.Float.Operations.HalveFirstWidest
public import CORALean.ContSet.Taylm.Float.Operations.PolyBoundsOn
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `Taylm.optBnbInPlace`

CORA's `optBnb` in CORA.cpp's order: from the unit box on, the box of the largest upper bound and
then that of the smallest lower bound, the first of each, are replaced in their place by their
halves, until neither end of the hull moves by more than `ε` times the width of the former hull. The
bounds on a box are `polyBoundsOn`.

## Inputs
* `T` – Taylor model
* `ε` – tolerance, relative to the width of the hull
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

/-- The piece `i` replaced by its halves, in its place. -/
@[step_of Taylm.optBnbInPlace]
def Taylm.step_replaceAt (bnd : (Fin n → Interval 𝕋) → Interval 𝕋) (i : ℕ)
    (l : List ((Fin n → Interval 𝕋) × Interval 𝕋)) : List ((Fin n → Interval 𝕋) × Interval 𝕋) :=
  l.take i ++ l[i]?.toList.flatMap (Taylm.halveFirstWidest bnd) ++ l.drop (i + 1)

/-- One step: the pieces of the largest upper and of the smallest lower bound halved. -/
@[step_of Taylm.optBnbInPlace]
def Taylm.step_bnbInPlace (bnd : (Fin n → Interval 𝕋) → Interval 𝕋)
    (l : List ((Fin n → Interval 𝕋) × Interval 𝕋)) : List ((Fin n → Interval 𝕋) × Interval 𝕋) :=
  let i := Taylm.argMaxIdx (l.map fun p => p.2.sup)
  let j := Taylm.argMaxIdx (l.map fun p => neg p.2.inf)
  let l' := Taylm.step_replaceAt bnd i l
  -- the piece of the lower bound moved one place if it stood behind the halved one
  if i = j then l' else Taylm.step_replaceAt bnd (if i < j then j + 1 else j) l'


-- =====================================  MAIN DEFINITION  ====================================== --

def Taylm.optBnbInPlace (T : Taylm 𝕋 n) (ε : 𝕋) (fuel : ℕ) : Option (Interval 𝕋) :=
  let bnd := Taylm.polyBoundsOn T.terms
  -- both ends move by at most `ε` times the former width
  let stop : Interval 𝕋 → Interval 𝕋 → Bool := fun a b =>
    let w := mulUp ε (subUp a.sup a.inf)
    le (absolute (subUp a.sup b.sup)) w && le (absolute (subUp b.inf a.inf)) w
  let X : Fin n → Interval 𝕋 := fun _ => ⟨neg one, one⟩
  -- the remainder, the error box absorbed into it
  let R := T.absorbRounding.rem
  (Taylm.bnbSearch (Taylm.step_bnbInPlace bnd) stop fuel [(X, bnd X)]).map fun b =>
    ⟨addDown b.inf R.inf, addUp b.sup R.sup⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
