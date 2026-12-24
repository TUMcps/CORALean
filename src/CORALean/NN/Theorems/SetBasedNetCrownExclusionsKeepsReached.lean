module

public import CORALean.NN.Operations.SetBasedNetCrownExclusions
public import CORALean.NN.Theorems.SetBasedNetExcludedKeepsReached
public import CORALean.NN.Theorems.SetBasedNetKeepsReachedOr
public import CORALean.NN.Theorems.SetBasedNetBetterRowsLe
public import CORALean.NN.Theorems.CrownNetBestBoundLe

@[expose] public section

/-!
# The exclusions after CROWN's optimized slopes are sound

Where the record's backward bound of every row holds on the box at any slopes, what the best of the
ascent excludes is not reached. The ascent itself plays no part.

## Inputs
* `make` – the record at slopes
* `start` – the slopes before the first step
* `A` – rows of the polytopes
* `b` – offsets of the rows
* `pc` – the case of each polytope
* `margin` – what a row's lower bound must exceed
* `o` – the steps of the ascent and Adam's numbers
* `x` – the box's center
* `r` – the box's radius
* `c` – its case
* `lower` – its rows' lower bounds so far
* `e` – the polytopes excluded so far
* `H` – what a remembered side says about an input
* `f` – the network
* `σ` – the box's remembered sides

## Hypotheses
* `hS` – the bounds so far hold on the box
* `he` – the exclusions so far are sound
* `h` – the record's bound of a row holds on the box at any slopes

## Conclusion
* the exclusions after the slopes are sound
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n k P K : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem SetBasedNet.crownExclusions_keepsReached (make : List (Array 𝕋) → CrownNet 𝕋 n k)
    (start : List (Array 𝕋)) (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ)
    (margin : 𝕋) (o : SetBasedNet.SlopeOptions 𝕋) (x r : Vector 𝕋 n) (c : ℕ) (lower : Array 𝕋)
    (e : List Bool) {H : SetBasedNet.Side → Vec ℝ n → Prop} {f : Vec ℝ n → Vec ℝ k}
    {σ : List SetBasedNet.Side} (hS : SetBasedNet.RowsHold H f A b (x, r, c, lower, σ))
    (he : SetBasedNet.KeepsReached H f A b pc margin x r c σ e)
    (h : ∀ α p i (z : Vec ℝ n),
      (∀ j, |z j - toReal (x.get j)| ≤ toReal (r.get j)) →
      (∀ a ∈ σ, H a z) → toReal ((make α).backwardBound (A p i) (fun j => x.get j)
        fun j => r.get j) ≤ ∑ j, toReal (A p i j) * f z j) : -- --- CONCL ---
    SetBasedNet.KeepsReached H f A b pc margin x r c σ
      (SetBasedNet.crownExclusions make start A b pc margin o x r c lower
        e).1 := by -- --- PROOF ---
  unfold SetBasedNet.crownExclusions
  split_ifs
  · exact he
  · refine SetBasedNet.keepsReached_or he (SetBasedNet.excluded_keepsReached fun z hz hσ p i => ?_)
    exact SetBasedNet.betterRows_le b _ _ _ p i (hS z hz hσ p i) fun _ =>
      CrownNet.bestBound_le _ _ _ _ _ _ _ _ fun α => h α p i z hz hσ

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
