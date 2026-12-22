module

public import CORALean.NN.Operations.Basic
public import CORALean.Global.StepOf

@[expose] public section

/-!
# The check of candidate counterexamples

CORA.cpp's `priv_check_points` with its default confirm: points of the cases' boxes, those of a loss
at most zero, are confirmed in binary32 on the network, the least loss first.

## Inputs
* `Φ` – the network over floats
* `round32` – the rounding to binary32
* `lo` – the lower ends of the boxes, one per case
* `hi` – their upper ends
* `A` – rows of the unsafe polytopes
* `b` – offsets of the rows
* `pc` – the case of each polytope
* `m` – the points confirmed at most
* `pts` – the points, each with its case

## Output
* the first confirmed point and its output
-/

-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n k P K : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The loss of the point `x` of case `c`: the least over the case's polytopes of their largest
row `A_k y - b_k`, `y = Φ x` (`none`: no polytope). -/
@[step_of SetBasedNet.checkPoints]
def SetBasedNet.step_loss (Φ : Vec 𝕋 n → Vec 𝕋 k) (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K)
    (pc : Fin P → ℕ) (x : Vector 𝕋 n) (c : ℕ) : Option 𝕋 :=
  let y : Vector 𝕋 k := Vector.ofFn (Φ fun j => x.get j)
  SetBasedNet.least ((List.finRange P).filterMap fun p =>
    if pc p == c then SetBasedNet.largest ((List.finRange K).map fun r =>
      subUp (dotUp (fun j => y.get j) (A p r)) (b p r)) else none)

/-- CORA.cpp's default confirm: the point rounded to binary32 lies in a case's box and its output
`Φ x` in a polytope of that case, each row summed from the left. -/
@[step_of SetBasedNet.checkPoints]
def SetBasedNet.step_confirm (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : 𝕋 → 𝕋) (lo hi : List (Vec 𝕋 n))
    (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ) (x : Vector 𝕋 n) :
    Option (Vec 𝕋 n × Vec 𝕋 k) :=
  let x32 : Vector 𝕋 n := x.map round32
  let y : Vector 𝕋 k := Vector.ofFn (Φ fun j => x32.get j)
  let hits := ((lo.zip hi).zipIdx).any fun ((l, u), c) =>
    (List.finRange n).all (fun i =>
      le (round32 (l i)) (x32.get i) && le (x32.get i) (round32 (u i)))
      && (List.finRange P).any fun p => pc p == c && (List.finRange K).all fun r =>
        le ((List.finRange k).foldl (fun s j => addUp s (mulUp (A p r j) (y.get j))) zero) (b p r)
  if hits then some (fun j => x32.get j, fun j => y.get j) else none


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `priv_check_points`: the points clamped to the boxes of their cases, those of a loss at most
zero by the least loss (stable), at most `m` of them confirmed in turn; the first confirmed. -/
def SetBasedNet.checkPoints (Φ : Vec 𝕋 n → Vec 𝕋 k) (round32 : 𝕋 → 𝕋) (lo hi : List (Vec 𝕋 n))
    (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ) (m : ℕ)
    (pts : List (Vector 𝕋 n × ℕ)) : Option (Vec 𝕋 n × Vec 𝕋 k) :=
  let zeroV : Vec 𝕋 n := fun _ => zero
  let clamped := pts.map fun (x, c) =>
    let l := lo.getD c zeroV
    let u := hi.getD c zeroV
    (Vector.ofFn fun j =>
      let a := if ltStrict (l j) (x.get j) then x.get j else l j
      if ltStrict a (u j) then a else u j, c)
  let scored := clamped.filterMap fun (x, c) => match SetBasedNet.step_loss Φ A b pc x c with
    | some v => if le v zero then some (x, v) else none
    | none => none
  let ranked := (scored.mergeSort fun s t => le s.2 t.2).take m
  ranked.findSome? fun (x, _) => SetBasedNet.step_confirm Φ round32 lo hi A b pc x

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
