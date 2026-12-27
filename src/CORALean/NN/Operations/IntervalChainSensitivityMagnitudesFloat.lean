module

public import CORALean.NN.Operations.IntervalChainSensitivityStackFloat
public import CORALean.Global.StepOf

@[expose] public section

/-!
# The sums and the largest entries of a float chain's Jacobians

`Real.IntervalChain.sensitivityMagnitudes` as boxes, from those of the Jacobians: `|S|` lies in
`[max(inf, -sup, 0), max(-inf, sup)]`, the sums round outward and the maxima are exact. At
round-to-nearest and a point both ends are CORA.cpp's `ZonoNet::sensitivity`.

## Inputs
* `n` – the inputs
* `k` – the outputs
* `c` – the chain
* `φ` – the floor
* `X` – the box of the points

## Output
* the largest entries per input, and per activation the sums and the largest entries
-/

-- Authors:       Claude Opus 5.6, Claude Sonnet 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The lower end of `|a|` over `[lo, hi]`. -/
@[step_of IntervalChain.sensitivityMagnitudes]
def IntervalChain.step_absDown (lo hi : 𝕋) : 𝕋 := maximum (maximum lo (neg hi)) zero

/-- The upper end of `|a|` over `[lo, hi]`. -/
@[step_of IntervalChain.sensitivityMagnitudes]
def IntervalChain.step_absUp (lo hi : 𝕋) : 𝕋 := maximum (neg lo) hi

/-- The largest of the values and `φ`. -/
@[step_of IntervalChain.sensitivityMagnitudes]
def IntervalChain.step_top {k : ℕ} (φ : 𝕋) (a : Fin k → 𝕋) : 𝕋 :=
  (List.finRange k).foldl (fun t i => maximum t (a i)) φ

/-- `(∑ᵢ |Sᵢⱼ|, max(φ, maxᵢ |Sᵢⱼ|))` per column `j`, as boxes. -/
@[step_of IntervalChain.sensitivityMagnitudes]
def IntervalChain.step_magnitudes {k m : ℕ} (φ : 𝕋) (S : Interval (Mat 𝕋 k m)) :
    Interval (Vec 𝕋 m) × Interval (Vec 𝕋 m) :=
  let lo i j := IntervalChain.step_absDown (S.inf i j) (S.sup i j)
  let hi i j := IntervalChain.step_absUp (S.inf i j) (S.sup i j)
  (⟨fun j => sumDown fun i => lo i j, fun j => sumUp fun i => hi i j⟩,
    ⟨fun j => IntervalChain.step_top φ fun i => lo i j,
      fun j => IntervalChain.step_top φ fun i => hi i j⟩)


-- =====================================  MAIN DEFINITION  ====================================== --

def IntervalChain.sensitivityMagnitudes {n k : ℕ} (c : IntervalChain 𝕋 n k) (φ : 𝕋)
    (X : Interval (Vec 𝕋 n)) :
    Interval (Vec 𝕋 n) × List (Σ m, Interval (Vec 𝕋 m) × Interval (Vec 𝕋 m)) :=
  let J := c.sensitivityStack X
  ((IntervalChain.step_magnitudes φ J.1).2,
    J.2.map fun ⟨m, S⟩ => ⟨m, IntervalChain.step_magnitudes φ S⟩)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
