module

public import CORALean.ContSet.Taylm.Float.Operations.Basic
public import CORALean.ContSet.Taylm.Float.Operations.BernsteinIdx
public import CORALean.ContSet.Taylm.Float.Operations.RangeMul
public import CORALean.Global.Float.ListSum
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `Taylm.optBernsteinTensor`

CORA's `optBernstein` in CORA.cpp's order: the coefficients of the monomials in a tensor of the
largest exponent per variable, and the map of one variable to the Bernstein coefficients
(`bernsteinEntryBounds`) applied along one axis after another; then the least and the greatest entry
and the remainder. The coefficients are those of `optBernstein`, which forms each by itself.

## Inputs
* `T` – Taylor model

## Output
* enclosure of its range by its Bernstein coefficients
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

/-- The entries of a tensor as an array, the first index running fastest. -/
@[step_of Taylm.optBernsteinTensor]
def Taylm.step_tensorStore {m : ℕ} {α : Type} (A : (Fin n → Fin m) → α) : Vector α (m ^ n) :=
  Vector.ofFn fun i => A (finFunctionFinEquiv.symm i)

/-- The entry `β` of a stored tensor. -/
@[step_of Taylm.optBernsteinTensor]
def Taylm.step_tensorEntry {m : ℕ} {α : Type} (v : Vector α (m ^ n)) (β : Fin n → Fin m) : α :=
  v.get (finFunctionFinEquiv β)

/-- The map `M` applied along the axis `k`, each entry summed from zero. -/
@[step_of Taylm.optBernsteinTensor]
def Taylm.step_tensorAxis {m : ℕ} (M : Fin m → Fin m → Interval 𝕋) (k : Fin n)
    (A : Vector (Interval 𝕋) (m ^ n)) : Vector (Interval 𝕋) (m ^ n) :=
  Taylm.step_tensorStore fun β => Taylm.sumRanges (fun l => Taylm.rangeMul (M (β k) l)
    (Taylm.step_tensorEntry A (Function.update β k l))) ⟨zero, zero⟩ (List.finRange m)

/-- The coefficient of the monomial `β` in the terms `L`. -/
@[step_of Taylm.optBernsteinTensor]
def Taylm.step_tensorCoef {m : ℕ} (L : List (𝕋 × (Fin n → ℕ))) (β : Fin n → Fin m) : Interval 𝕋 :=
  let c := (L.filter fun a => ∀ k, a.2 k = (β k).val).map Prod.fst
  ⟨listSumDown c, listSumUp c⟩


-- =====================================  MAIN DEFINITION  ====================================== --

def Taylm.optBernsteinTensor (T : Taylm 𝕋 n) : Interval 𝕋 :=
  let N := (T.terms.map fun a => Finset.univ.sup a.2).foldr max 0
  -- the map of one variable, a row per Bernstein coefficient
  let M := Vector.ofFn fun j : Fin (N + 1) => Vector.ofFn fun l : Fin (N + 1) =>
    Taylm.bernsteinEntryBounds (𝕋 := 𝕋) N l j
  -- the tensor, mapped along every axis
  let A := (List.finRange n).foldl
    (fun A k => Taylm.step_tensorAxis (fun j l => (M.get j).get l) k A)
    (Taylm.step_tensorStore (Taylm.step_tensorCoef T.terms))
  -- its range, and the remainder with the error box in it
  let I := Taylm.bernsteinIdx n N
  let R := T.absorbRounding.rem
  ⟨addDown (Taylm.listMin (fun β => (Taylm.step_tensorEntry A β).inf) I) R.inf,
    addUp (Taylm.listMax (fun β => (Taylm.step_tensorEntry A β).sup) I) R.sup⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
