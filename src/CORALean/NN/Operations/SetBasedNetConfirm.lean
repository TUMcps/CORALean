module

public import CORALean.Global.StepOf
public import CORALean.NN.Definitions.SetBasedNetRound32
public import CORALean.NN.Operations.Basic

@[expose] public section

/-!
# The confirm check of a candidate counterexample

CORA.cpp's default confirm: the point rounded to binary32 is moved into the box of a case and
evaluated there, where the box may have no binary32 numbers. The point moved is the one reported. A
case is tried if the point lies between the ends of its box rounded to binary32; for a box of
binary32 numbers the point stays where it is.

## Inputs
* `Φ` – the network over floats
* `round32` – the roundings to binary32
* `lo` – the lower ends of the boxes, one per case
* `hi` – their upper ends
* `A` – rows of the unsafe polytopes
* `b` – offsets of the rows
* `pc` – the case of each polytope
* `x` – the point

## Output
* the point moved and its output, for the first case that has them in its box and a polytope
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n k P : ℕ} {K : Fin P → ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The check for the case `c` with the box `l`, `u`, each row summed from the left. -/
@[step_of SetBasedNet.confirm]
def SetBasedNet.step_confirmCase (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : SetBasedNet.Round32 𝕋)
    (l u : Vec 𝕋 n) (c : ℕ) (A : (p : Fin P) → Mat 𝕋 (K p) k)
    (b : (p : Fin P) → Vec 𝕋 (K p)) (pc : Fin P → ℕ)
    (x32 : Vector 𝕋 n) : Option (Vec 𝕋 n × Vec 𝕋 k) :=
  if (List.finRange n).all fun i =>
      le (round32.near (l i)) (x32.get i) && le (x32.get i) (round32.near (u i)) then
    -- the point moved into the box and evaluated there
    let z : Vector 𝕋 n := Vector.ofFn fun i => maximum (l i) (minimum (x32.get i) (u i))
    let y : Vector 𝕋 k := Vector.ofFn (Φ fun j => z.get j)
    if ((List.finRange n).all fun i => le (l i) (z.get i) && le (z.get i) (u i)) &&
        (List.finRange P).any fun p => pc p == c && (List.finRange (K p)).all fun r =>
          le ((List.finRange k).foldl (fun s j => addUp s (mulUp (A p r j) (y.get j))) zero) (b p r)
    then some (fun j => z.get j, fun j => y.get j) else none
  else none


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The first case for which the point holds, with the point moved into its box. -/
def SetBasedNet.confirm (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : SetBasedNet.Round32 𝕋)
    (lo hi : List (Vec 𝕋 n)) (A : (p : Fin P) → Mat 𝕋 (K p) k)
    (b : (p : Fin P) → Vec 𝕋 (K p)) (pc : Fin P → ℕ)
    (x : Vector 𝕋 n) : Option (Vec 𝕋 n × Vec 𝕋 k) :=
  let x32 := x.map round32.near
  (lo.zip hi).zipIdx.findSome? fun ((l, u), c) =>
    SetBasedNet.step_confirmCase Φ round32 l u c A b pc x32

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
