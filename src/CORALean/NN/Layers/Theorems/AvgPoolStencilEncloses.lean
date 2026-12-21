module

public import CORALean.NN.Layers.Theorems.Basic
public import CORALean.NN.Layers.Operations.AvgPoolStencil
public import CORALean.NN.Layers.Theorems.LinearFoldedEncloses

@[expose] public section

/-!
# `Layer.avgPoolStencil` encloses the window mean

The exact weight `1 / area` lies between the two rounded quotients, so `Layer.linearFolded`
encloses the matrix holding it where a tap reads an input.

## Inputs
* `area` – number of entries of the window
* `tap` – taps of the windows

## Hypotheses
* `harea` – the area is positive

## Conclusion
* each output encloses the sum of the inputs its window reads, divided by the area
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


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The fold picks the weight where some tap reads the input, and zero otherwise. -/
private theorem Layer.aux_toReal_stencilMat (tap : Fin m → Fin k → Option (Fin n))
    (w : Fin m → 𝕋) (j : Fin m) (i : Fin n) : -- --- CONCL ---
    toReal (Layer.step_stencilMat tap w j i)
      = if ∃ l, tap j l = some i then toReal (w j) else 0 := by -- --- PROOF ---
  have h : ∀ (k : ℕ) (t : Fin k → Option (Fin n)),
      Fin.foldr k (fun l acc => if t l = some i then w j else acc) zero
        = if ∃ l, t l = some i then w j else zero := by
    intro k
    induction k with
    | zero => intro t; simp [Fin.foldr_zero]
    | succ k ih =>
      intro t
      rw [Fin.foldr_succ, ih fun l => t l.succ]
      simp only [Fin.exists_fin_succ (P := fun l => t l = some i)]
      by_cases h0 : t 0 = some i <;> simp [h0]
  rw [show Layer.step_stencilMat tap w j i = _ from h k (tap j)]
  split <;> simp [toReal_zero]


-- =======================================  MAIN THEOREM  ======================================= --

theorem Layer.avgPoolStencil_encloses (area : 𝕋) (tap : Fin m → Fin k → Option (Fin n))
    (harea : 0 < toReal area) : -- --- CONCL ---
    (Layer.avgPoolStencil (S := S) area tap).Encloses fun x j =>
      (∑ i, if ∃ l, tap j l = some i then x i else 0) / toReal area := by -- --- PROOF ---
  -- the exact weight matrix of the windows
  set A : Matrix (Fin m) (Fin n) ℝ := fun j i =>
    if ∃ l, tap j l = some i then 1 / toReal area else 0 with hAdef
  have h := Layer.linearFolded_encloses (S := S)
    (Layer.step_stencilMat tap fun _ => divUp FloatOps.one area) (fun _ => FloatOps.zero)
    ⟨Layer.step_stencilMat tap fun _ => divDown FloatOps.one area,
      Layer.step_stencilMat tap fun _ => divUp FloatOps.one area⟩
    ⟨fun _ => FloatOps.zero, fun _ => FloatOps.zero⟩ A 0
    (fun j i => by
      simp only [Layer.aux_toReal_stencilMat, hAdef]
      split
      · have h1 := divDown_le_div (FloatOps.one : 𝕋) area harea
        have h2 := div_le_divUp (FloatOps.one : 𝕋) area harea
        rw [toReal_one] at h1 h2
        exact ⟨h1, h2⟩
      · exact ⟨le_rfl, le_rfl⟩)
    (fun _ => by simp [toReal_zero])
  -- the matrix applied to `x` is the window sum divided by the area
  refine h.congr fun x => funext fun j => ?_
  simp only [add_zero, Matrix.mulVec, dotProduct, hAdef, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  split <;> simp [div_eq_inv_mul]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
