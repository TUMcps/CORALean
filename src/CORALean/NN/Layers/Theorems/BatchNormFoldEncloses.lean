module

public import CORALean.NN.Layers.Theorems.Basic
public import CORALean.NN.Layers.Operations.BatchNormFold
public import CORALean.NN.Layers.Definitions.BatchNorm
public import CORALean.NN.Layers.Theorems.LinearFoldedEncloses
public import CORALean.Global.Float.SqrtDownCoraLe

@[expose] public section

/-!
# `Layer.batchNormFold` encloses batch normalization

The exact factor `γ / √(σ² + ε)` lies between the quotients of `γ` by the two rounded roots, and
the bias `β - μ factor` between `β` minus the products of `μ` and those bounds.

## Inputs
* `chan` – channel of each coordinate
* `p` – Newton steps of the roots, where the format has no root of its own
* `scale` – `γ` per channel
* `offset` – `β` per channel
* `mean` – `μ` per channel
* `var` – `σ²` per channel
* `eps` – `ε`

## Hypotheses
* `hpos` – the root of every channel, from below, is positive

## Conclusion
* the layer encloses CORA's `x ↦ γ (x - μ) / √(σ² + ε) + β`, folded as `batchNormScale`,
  `batchNormShift`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Matrix ContSet ContSetLike Plus Mtimes Float Float.FloatOps Float.SoundFloatArithmetic

variable {𝕋 : Type} [Float.FloatOps 𝕋] [Float.SoundFloatArithmetic 𝕋]
  {S : ℕ → Type} [∀ n, ContSetLike (S n) (Vec ℝ n)] [∀ n, Plus (S n) (Vec ℝ n)]
  [Mtimes (Mat 𝕋) S] [Float.IntervalOuter S 𝕋] [Float.OfInterval S 𝕋]
  [Float.AddError S 𝕋] {n m k c : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Layer.batchNormFold_encloses (chan : Fin n → Fin c) (p : ℕ)
    (scale offset mean var : Vec 𝕋 c) (eps : 𝕋)
    (hpos : ∀ i, 0 < toReal (sqrtDownCora p (addDown (var i) eps))) : -- --- CONCL ---
    (Layer.batchNormFold (S := S) chan p scale offset mean var eps).Encloses fun x j =>
      Real.batchNormScale (toReal (scale (chan j))) (toReal (var (chan j))) (toReal eps) * x j
        + Real.batchNormShift (toReal (scale (chan j))) (toReal (offset (chan j)))
          (toReal (mean (chan j))) (toReal (var (chan j))) (toReal eps) := by -- --- PROOF ---
  set F : Fin c → ℝ := fun i =>
    Real.batchNormScale (toReal (scale i)) (toReal (var i)) (toReal eps) with hF
  -- the two roots, and the rounded factor and bias of the definition
  set rlo : Vec 𝕋 c := fun i => sqrtDownCora p (addDown (var i) eps) with hrlo
  set rhi : Vec 𝕋 c := fun i => sqrtUp p (addUp (var i) eps) with hrhi
  set factor : Vec 𝕋 c := fun i => divUp (scale i) (rhi i) with hfactor
  set flo : Vec 𝕋 c := fun i => minimum (divDown (scale i) (rlo i)) (divDown (scale i) (rhi i))
    with hflo
  set fhi : Vec 𝕋 c := fun i => maximum (divUp (scale i) (rlo i)) (divUp (scale i) (rhi i))
    with hfhi
  -- the exact factor between the quotients by the two roots
  have hfac : ∀ i, toReal (flo i) ≤ F i ∧ F i ≤ toReal (fhi i) := by
    intro i
    set r := Real.sqrt (toReal (var i) + toReal eps) with hr
    have h1 : toReal (rlo i) ≤ r :=
      le_trans (sqrtDownCora_le _ _) (Real.sqrt_le_sqrt (addDown_le_add _ _))
    have h2 : r ≤ toReal (rhi i) :=
      le_trans (Real.sqrt_le_sqrt (add_le_addUp _ _)) (le_sqrtUp p _)
    have hlopos : 0 < toReal (rlo i) := hpos i
    have hrpos : 0 < r := lt_of_lt_of_le hlopos h1
    have hhipos : 0 < toReal (rhi i) := lt_of_lt_of_le hrpos h2
    have hFi : F i = toReal (scale i) / r := rfl
    simp only [hflo, hfhi, toReal_minimum, toReal_maximum, hFi]
    -- a nonnegative numerator shrinks with a larger divisor, a nonpositive one grows
    rcases le_total 0 (toReal (scale i)) with hs | hs
    · exact ⟨le_trans (min_le_right _ _) (le_trans (divDown_le_div _ _ hhipos)
          (div_le_div_of_nonneg_left hs hrpos h2)),
        le_trans (le_trans (div_le_div_of_nonneg_left hs hlopos h1)
          (div_le_divUp _ _ hlopos)) (le_max_left _ _)⟩
    · have key : ∀ {a b : ℝ}, 0 < a → a ≤ b → toReal (scale i) / a ≤ toReal (scale i) / b := by
        intro a b ha hab
        have := div_le_div_of_nonneg_left (neg_nonneg.2 hs) ha hab
        rw [neg_div, neg_div] at this
        exact neg_le_neg_iff.1 this
      exact ⟨le_trans (min_le_left _ _) (le_trans (divDown_le_div _ _ hlopos) (key hlopos h1)),
        le_trans (le_trans (key hrpos h2) (div_le_divUp _ _ hhipos)) (le_max_right _ _)⟩
  have hdiag : ∀ (v : Fin n → 𝕋) (j i : Fin n),
      toReal (diagonalBlock v j i) = if j = i then toReal (v j) else 0 :=
    fun v j i => toReal_diagonalBlock v j i
  -- the generic enclosure at these boxes
  have h := Layer.linearFolded_encloses (S := S) (diagonalBlock fun j => factor (chan j))
    (fun j => subUp (offset (chan j)) (mulUp (mean (chan j)) (factor (chan j))))
    ⟨diagonalBlock fun j => flo (chan j), diagonalBlock fun j => fhi (chan j)⟩
    ⟨fun j => subDown (offset (chan j)) (Float.Interval.mulHi (mean (chan j)) (mean (chan j))
        (flo (chan j)) (fhi (chan j))),
      fun j => subUp (offset (chan j)) (Float.Interval.mulLo (mean (chan j)) (mean (chan j))
        (flo (chan j)) (fhi (chan j)))⟩
    (Matrix.diagonal fun j => F (chan j))
    (fun j => toReal (offset (chan j)) - toReal (mean (chan j)) * F (chan j))
    (fun j i => by
      simp only [hdiag, Matrix.diagonal_apply]
      split
      · exact hfac (chan j)
      · exact ⟨le_rfl, le_rfl⟩)
    (fun j => by
      have hm := Float.Interval.mul_between_corners (a := mean (chan j)) (b := mean (chan j))
        (y := toReal (mean (chan j))) le_rfl le_rfl (hfac (chan j)).1 (hfac (chan j)).2
      exact ⟨le_trans (subDown_le_sub _ _) (sub_le_sub_left hm.2 _),
        le_trans (sub_le_sub_left hm.1 _) (sub_le_subUp _ _)⟩)
  -- the diagonal matrix and the bias are CORA's scale and shift
  refine h.congr fun x => funext fun j => ?_
  rw [Pi.add_apply, Matrix.mulVec_diagonal]
  simp only [Real.batchNormShift, hF, mul_comm (toReal (mean (chan j)))]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
