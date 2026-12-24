module

public import CORALean.ContSet.Interval.Float.Operations.MulHi
public import CORALean.ContSet.Interval.Float.Operations.MulLo
public import Mathlib.Data.List.FinRange

@[expose] public section

/-!
# The terms of a contraction with three vectors

CORA.cpp's `aux_triple_products`: for every triple `(j, k, l)`, `l` fastest, the product `(u j v k)
w l` and the tensor's entry times it, both ends rounded outward. At `nearest` the two ends are the
product to nearest.

## Inputs
* `T` – tensor
* `u` – first vector
* `v` – second vector
* `w` – third vector
* `i` – output coordinate

## Output
* one interval per triple
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n m : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The terms `T i j k l * ((u j * v k) * w l)`, the last index fastest. -/
def Zonotope.tripleTerms (T : Fin m → Fin n → Mat 𝕋 n n) (u v w : Vec 𝕋 n) (i : Fin m) :
    List (Interval 𝕋) :=
  (List.finRange n).flatMap fun j => (List.finRange n).flatMap fun k => (List.finRange n).map
      fun l =>
    -- the product of the three entries, then the tensor's entry times it
    let q : Interval 𝕋 := ⟨mulDown (u j) (v k), mulUp (u j) (v k)⟩
    let r : Interval 𝕋 := ⟨Interval.mulLo q.inf q.sup (w l) (w l),
      Interval.mulHi q.inf q.sup (w l) (w l)⟩
    ⟨Interval.mulLo (T i j k l) (T i j k l) r.inf r.sup,
      Interval.mulHi (T i j k l) (T i j k l) r.inf r.sup⟩

variable [SoundFloatArithmetic 𝕋]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
