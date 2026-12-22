module

public import CORALean.ContSet.Zonotope.Float.Zonotope
public import CORALean.Global.Float.Sqrt
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `Zonotope.reduceCombastelCora`

CORA.cpp's `Zonotope::reduce_combastel` in its order, so that a run at the round-to-nearest scalar
is CORA.cpp's bit for bit on its lean backend; the box is rounded up, which encloses at every
scalar (`reduceCombastelCora_outer`). The zero generators are dropped first; with at most
`o n` left the zonotope is returned as it is. Otherwise the `k = count - (o - 1) n` shortest
generators by the 2-norm (`sqrtUp p` of the sum of squares from the last term, the smallest first,
a tie to the first) become the box, its radius in each coordinate their absolute values summed in
that order from the last; the others stay in their order, then the box, one axis generator per
coordinate. `Zonotope.reduceCombastel` ranks by the squared length and keeps the zero generators.

## Inputs
* `p` – the precision of the square root
* `Z` – zonotope
* `o` – target order

## Output
* zonotope keeping the longest generators and boxing the rest
-/

-- Authors:       Claude Opus 5.5, Claude Sonnet 5.6
-- Written:       17-December-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The generators with an entry that is not zero, in their order. -/
@[step_of Zonotope.reduceCombastelCora]
def Zonotope.step_nonzeroCora (Z : Zonotope (Vec 𝕋 n)) : List (Fin Z.h) :=
  (List.finRange Z.h).filter fun j =>
    (List.finRange n).any fun i => !(le (Z.G j i) zero && le zero (Z.G j i))

/-- The 2-norm of generator `j`: the square root of the sum of its squares from the last term. -/
@[step_of Zonotope.reduceCombastelCora]
def Zonotope.step_lengthCora (p : ℕ) (Z : Zonotope (Vec 𝕋 n)) (j : Fin Z.h) : 𝕋 :=
  sqrtUp p (sumDown fun i => mulDown (Z.G j i) (Z.G j i))

/-- The `k` shortest of the generators `js`, the shortest first and a tie to the first. -/
@[step_of Zonotope.reduceCombastelCora]
def Zonotope.step_shortestCora (p : ℕ) (Z : Zonotope (Vec 𝕋 n)) (js : List (Fin Z.h)) (k : ℕ) :
    List (Fin Z.h) :=
  let metric : Vector 𝕋 Z.h := Vector.ofFn (Z.step_lengthCora p)       -- ‖g‖₂ per generator
  ((js.mergeSort fun a b => le metric[a] metric[b]).take k)

/-- The radius of the box of the generators `js` in each coordinate, summed from the last and
rounded up. -/
@[step_of Zonotope.reduceCombastelCora]
def Zonotope.step_boxCora (Z : Zonotope (Vec 𝕋 n)) (js : List (Fin Z.h)) : Vec 𝕋 n :=
  fun i => sumUp fun l : Fin js.length => absolute (Z.G js[l] i)


-- =====================================  MAIN DEFINITION  ====================================== --

def Zonotope.reduceCombastelCora (p : ℕ) (Z : Zonotope (Vec 𝕋 n)) (o : ℕ) :
    Zonotope (Vec 𝕋 n) :=
  let js := Z.step_nonzeroCora
  if js.length ≤ n * o then Z else
    let picked := Z.step_shortestCora p js (js.length - n * (o - 1))
    let kept := js.filter fun j => !picked.contains j                    -- in their order
    { h := kept.length + n
      c := Z.c
      G := Fin.append (fun l => Z.G kept[l]) (diagonalBlock (Z.step_boxCora picked))
      I_error := Z.I_error }

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
