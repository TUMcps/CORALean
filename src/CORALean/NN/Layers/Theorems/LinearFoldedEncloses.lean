module

public import CORALean.NN.Layers.Definitions.Basic
public import CORALean.NN.Layers.Operations.LinearFolded
public import CORALean.NN.Layers.Theorems.LinearEncloses
public import CORALean.ContSet.Interval.Float.Theorems.Basic
public import CORALean.ContSet.Interval.Float.Theorems.MulBetweenCorners

@[expose] public section

/-!
# `Layer.linearFolded` encloses `x ↦ A x + d` for every `A`, `d` in its boxes

The set of `Layer.linear` holds `W x + b`, and the rest `(A - W) x + (d - b)` lies coordinatewise
in the box `linearFolded` adds, `x` being in the box of the set.

## Inputs
* `W` – stored weights
* `b` – stored bias
* `IW` – box of the exact weights
* `Ib` – box of the exact bias
* `A` – exact weights
* `d` – exact bias

## Hypotheses
* `hA` – `A` lies in `IW`
* `hd` – `d` lies in `Ib`

## Conclusion
* the layer encloses `x ↦ A x + d`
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

theorem Layer.linearFolded_encloses (W : Mat 𝕋 m n) (b : Vec 𝕋 m) (IW : Float.Interval (Mat 𝕋 m n))
    (Ib : Float.Interval (Vec 𝕋 m)) (A : Matrix (Fin m) (Fin n) ℝ) (d : Vec ℝ m)
    (hA : ∀ j i, toReal (IW.inf j i) ≤ A j i ∧ A j i ≤ toReal (IW.sup j i))
    (hd : ∀ j, toReal (Ib.inf j) ≤ d j ∧ d j ≤ toReal (Ib.sup j)) : -- --- CONCL ---
    (Layer.linearFolded (S := S) W b IW Ib).Encloses fun x => A *ᵥ x + d := by -- --- PROOF ---
  refine ⟨fun s x hx => ?_⟩
  have hJ : ∀ i, toReal ((IntervalOuter.interval s : Float.Interval (Vec 𝕋 n)).inf i) ≤ x i
      ∧ x i ≤ toReal ((IntervalOuter.interval s : Float.Interval (Vec 𝕋 n)).sup i) :=
    IntervalOuter.interval_outer (𝕋 := 𝕋) s hx
  have hlin : toRealMat W *ᵥ x + toRealVec b ∈ toSet ((Layer.linear (S := S) W b).enclose s) :=
    (Layer.linear_encloses W b).enclose_outer s x hx
  -- the exact image is the stored one plus the rest
  have hsplit : A *ᵥ x + d = (toRealMat W *ᵥ x + toRealVec b)
      + ((A *ᵥ x - toRealMat W *ᵥ x) + (d - toRealVec b)) := by
    abel
  rw [hsplit]
  refine AddError.addError_outer (𝕋 := 𝕋) _ _ (Set.add_mem_add hlin fun j => ?_)
  -- one coordinate of the rest, term by term
  have hterm : ∀ i, (A j i - toReal (W j i)) * x i
      = A j i * x i - toReal (W j i) * x i := fun i => sub_mul _ _ _
  have hsum : (A *ᵥ x - toRealMat W *ᵥ x) j = ∑ i, (A j i - toReal (W j i)) * x i := by
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, hterm, Finset.sum_sub_distrib]
    rfl
  -- each product of a weight gap and a coordinate, and the bias gap, in their rounded bounds
  have hb := fun i => Float.Interval.mul_between_corners (a := subDown (IW.inf j i) (W j i))
    (b := subUp (IW.sup j i) (W j i)) (y := A j i - toReal (W j i))
    (le_trans (subDown_le_sub _ _) (sub_le_sub_right (hA j i).1 _))
    (le_trans (sub_le_sub_right (hA j i).2 _) (sub_le_subUp _ _)) (hJ i).1 (hJ i).2
  have hlo := le_trans (subDown_le_sub (Ib.inf j) (b j)) (sub_le_sub_right (hd j).1 _)
  have hhi := le_trans (sub_le_sub_right (hd j).2 _) (sub_le_subUp (Ib.sup j) (b j))
  have hrest : (A *ᵥ x - toRealMat W *ᵥ x + (d - toRealVec b)) j
      = (∑ i, (A j i - toReal (W j i)) * x i) + (d j - toReal (b j)) := by
    rw [Pi.add_apply, hsum]
    rfl
  -- summed with outward rounding
  show _ ≤ (A *ᵥ x - toRealMat W *ᵥ x + (d - toRealVec b)) j
    ∧ (A *ᵥ x - toRealMat W *ᵥ x + (d - toRealVec b)) j ≤ _
  rw [hrest]
  exact ⟨le_trans (addDown_le_add _ _) (add_le_add
      (le_trans (sumDown_le_sum _) (Finset.sum_le_sum fun i _ => (hb i).1)) hlo),
    le_trans (add_le_add (le_trans (Finset.sum_le_sum fun i _ => (hb i).2) (sum_le_sumUp _)) hhi)
      (add_le_addUp _ _)⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
