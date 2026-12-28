module

public import CORALean.Global.Float.FloatOps
public import CORALean.Global.StepOf
public import Mathlib.Data.List.FinRange

@[expose] public section

/-!
# `dependentTerms` of a matrix zonotope, generic in the scalar

`r² M²` and `I + M r + ½ M² r²` for the members `M` of the matrix zonotope with center `C` and
generators `G`, in CORA.cpp's order: the generators are `C Gᵢ + Gᵢ C`, then the halves of `Gᵢ²`,
then `Gᵢ Gⱼ + Gⱼ Gᵢ` for the pairs `i < j` row by row. Products of matrices and the sum of the
squares run from the last term on.

## Inputs
* `C` – center
* `G` – generators
* `r` – time step

## Output
* number of generators, center and generators of the square, center and generators of the sum
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n h : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The product of two matrices, the terms summed from the last on. -/
@[step_of MatExp.dependentTermsMatZonoFloat]
def MatExp.step_mulDep (A B : Fin n → Fin n → 𝕋) : Fin n → Fin n → 𝕋 := fun i j =>
  (List.finRange n).foldr (fun k acc => addUp (mulUp (A i k) (B k j)) acc) zero

/-- The pairs `i < j`, row by row. -/
@[step_of MatExp.dependentTermsMatZonoFloat]
def MatExp.step_pairsDep (h : ℕ) : List (Fin h × Fin h) :=
  (List.finRange h).flatMap fun i =>
    ((List.finRange h).filter fun j => i.val < j.val).map (Prod.mk i)


-- =====================================  MAIN DEFINITION  ====================================== --

def MatExp.dependentTermsMatZonoFloat (C : Fin n → Fin n → 𝕋) (G : Fin h → Fin n → Fin n → 𝕋)
    (r : 𝕋) :
    let l := h + h + (MatExp.step_pairsDep h).length
    ((Fin n → Fin n → 𝕋) × (Fin l → Fin n → Fin n → 𝕋)) ×
      ((Fin n → Fin n → 𝕋) × (Fin l → Fin n → Fin n → 𝕋)) :=
  let r2 := mulUp r r
  let half : 𝕋 := divUp one (addUp one one)
  let mul := fun A B : Fin n → Fin n → 𝕋 => MatExp.step_mulDep A B
  let pairs := MatExp.step_pairsDep h
  -- the center of the square
  let squares := fun i => mul (G i) (G i)
  let center := fun a b => addUp (mulUp (mul C C a b) r2)
    (mulUp (mulUp ((List.finRange h).foldr (fun i acc => addUp (squares i a b) acc) zero) half) r2)
  -- its three blocks of generators
  let linear := fun i a b => mulUp (addUp (mul C (G i) a b) (mul (G i) C a b)) r2
  let diag := fun i a b => mulUp (mulUp (squares i a b) half) r2
  let mixed := fun (k : Fin pairs.length) a b =>
    mulUp (addUp (mul (G (pairs[k]).1) (G (pairs[k]).2) a b)
      (mul (G (pairs[k]).2) (G (pairs[k]).1) a b)) r2
  let square := Fin.append (Fin.append linear diag) mixed
  -- the sum with the identity, the generators of `A r` in the first block
  let sumCenter := fun a b =>
    addUp (addUp (if a = b then one else zero) (mulUp (C a b) r)) (mulUp (center a b) half)
  let sum := Fin.append (Fin.append
    (fun i a b => addUp (mulUp (linear i a b) half) (mulUp (G i a b) r))
    (fun i a b => mulUp (diag i a b) half)) (fun k a b => mulUp (mixed k a b) half)
  ((center, square), (sumCenter, sum))

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
