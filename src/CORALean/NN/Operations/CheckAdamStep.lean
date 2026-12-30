module

public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Algebra.Order.Group.Unbundled.Abs

@[expose] public section

/-!
# Whether new parameters are one step of Adam from the old ones, up to a tolerance

One step of Adam at time `t`, computed over ℚ; the root of the corrected second moment is given
by a lower and an upper bound, which the check verifies by their squares.

## Inputs
* `tol` – tolerance per entry
* `lr` – learning rate
* `b1` – decay of the first moment
* `b2` – decay of the second moment
* `ε` – constant added to the root
* `lam` – weight decay
* `t` – number of the step, from 1
* `ams` – whether the largest second moment is kept
* `w` – parameters
* `g` – gradients
* `m` – first moment before the step
* `v` – second moment before the step
* `vmax` – largest second moment before the step
* `w'` – claimed parameters
* `m'` – claimed first moment
* `v'` – claimed second moment
* `vmax'` – claimed largest second moment
* `lo` – lower bounds of the root
* `hi` – upper bounds of the root

## Output
* whether the claimed values are near the step
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def NeuralNetwork.checkAdamStep (tol lr b1 b2 ε lam : ℚ) (t : ℕ) (ams : Bool)
    (w g m v vmax w' m' v' vmax' lo hi : Fin n → ℚ) : Bool :=
  (0 < ε ∧ ∀ i,
    let d := g i + lam * w i
    let mn := b1 * m i + (1 - b1) * d
    let vn := b2 * v i + (1 - b2) * d ^ 2
    let top := if ams then max (vmax i) vn else vn
    let mh := mn / (1 - b1 ^ t)
    let vh := top / (1 - b2 ^ t)
    |m' i - mn| ≤ tol ∧ |v' i - vn| ≤ tol ∧ (ams = true → |vmax' i - top| ≤ tol) ∧
      0 ≤ lo i ∧ lo i ^ 2 ≤ vh ∧ vh ≤ hi i ^ 2 ∧ 0 ≤ hi i ∧
      |w' i - (w i - lr * mh / (lo i + ε))| ≤ tol ∧
      |w' i - (w i - lr * mh / (hi i + ε))| ≤ tol : Bool)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
