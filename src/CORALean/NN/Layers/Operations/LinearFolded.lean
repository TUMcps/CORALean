module

public import CORALean.ContSet.Conversion.Float.Interfaces
public import CORALean.NN.Layers.Layer
public import CORALean.NN.Layers.Operations.Linear
public import CORALean.ContSet.Interval.Float.Operations.MulHi
public import CORALean.ContSet.Interval.Float.Operations.MulLo

@[expose] public section

/-!
# A linear layer whose stored weights are rounded

`Layer.linear` at stored weights `W`, `b` that were computed with rounding, with the exact weights
known to lie in `IW` and `Ib`: the gap to them, over the box of the set, goes to the error box. At
round-to-nearest `IW` and `Ib` are `W` and `b`, so the box is zero and the set is `Layer.linear`'s.

## Inputs
* `W` – stored weight matrix
* `b` – stored bias
* `IW` – interval matrix holding the exact weights
* `Ib` – interval vector holding the exact bias

## Output
* layer `s ↦ W s + b`, the weight and bias errors added
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open ContSet ContSetLike Plus Mtimes Float Float.FloatOps

variable {𝕋 : Type} [Float.FloatOps 𝕋] [Float.SoundFloatArithmetic 𝕋]
  {S : ℕ → Type} [∀ n, ContSetLike (S n) (Vec ℝ n)] [∀ n, Plus (S n) (Vec ℝ n)]
  [Mtimes (Mat 𝕋) S] [Float.IntervalOuter S 𝕋] [Float.OfInterval S 𝕋]
  [Float.AddError S 𝕋] {n m k c : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def Layer.linearFolded (W : Mat 𝕋 m n) (b : Vec 𝕋 m) (IW : Float.Interval (Mat 𝕋 m n))
    (Ib : Float.Interval (Vec 𝕋 m)) : Layer S n m where
  enclose s :=
    let J : Float.Interval (Vec 𝕋 n) := IntervalOuter.interval s
    let E : Float.Interval (Vec 𝕋 m) :=             -- `(A - W) x + (c - b)` over the box of `s`
      ⟨fun j => addDown (sumDown fun i => Float.Interval.mulLo
          (subDown (IW.inf j i) (W j i)) (subUp (IW.sup j i) (W j i)) (J.inf i) (J.sup i))
          (subDown (Ib.inf j) (b j)),
       fun j => addUp (sumUp fun i => Float.Interval.mulHi
          (subDown (IW.inf j i) (W j i)) (subUp (IW.sup j i) (W j i)) (J.inf i) (J.sup i))
          (subUp (Ib.sup j) (b j))⟩
    AddError.addError E ((Layer.linear (S := S) W b).enclose s)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
