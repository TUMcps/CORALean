module

public import CORALean.ContSet.Ellipsoid.Float.Operations.Basic
public import CORALean.ContSet.Ellipsoid.Float.Theorems.CheckCloseSound

@[expose] public section

/-!
# Generators that pass the check reproduce the shape matrix

## Inputs
* `tol` – tolerance
* `Q` – the shape matrix
* `G` – the generators
* `l` – a direction

## Hypotheses
* `h` – the check passes

## Conclusion
* `Σ (lᵀ g)²` is within `tol (1 + Σ |Q|) (Σ |l|)²` of `lᵀ Q l`: along every direction the
  generators reach, in the 2-norm of the factors, as far as the ellipsoid
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix

variable {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

private theorem Ellipsoid.aux_gram (G : List (Fin n → ℚ)) (l : Fin n → ℝ) : -- --- CONCL ---
    l ⬝ᵥ (Matrix.map (fun i j => (G.map fun g => g i * g j).sum) (Rat.cast : ℚ → ℝ) *ᵥ l) =
      (G.map fun g => (l ⬝ᵥ fun i => (g i : ℝ)) ^ 2).sum := by -- --- PROOF ---
  induction G with
  | nil => simp [dotProduct, mulVec]
  | cons g G ih =>
    have : (Matrix.map (fun i j => ((g :: G).map fun g => g i * g j).sum) (Rat.cast : ℚ → ℝ)) =
        vecMulVec (fun i => (g i : ℝ)) (fun i => (g i : ℝ)) +
          Matrix.map (fun i j => (G.map fun g => g i * g j).sum) (Rat.cast : ℚ → ℝ) := by
      ext i j
      simp [vecMulVec_apply]
    rw [this, add_mulVec, dotProduct_add, ih, List.map_cons, List.sum_cons, vecMulVec_mulVec]
    simp [dotProduct_comm _ l, pow_two]


-- =======================================  MAIN THEOREM  ======================================= --

theorem Ellipsoid.checkGram_sound {tol : ℚ} {Q : Matrix (Fin n) (Fin n) ℚ} {G : List (Fin n → ℚ)}
    (h : Ellipsoid.checkGram tol Q G = true) (l : Fin n → ℝ) :
    |(G.map fun g => (l ⬝ᵥ fun i => (g i : ℝ)) ^ 2).sum - l ⬝ᵥ (Q.map (Rat.cast : ℚ → ℝ) *ᵥ l)| ≤
      ((tol * (1 + ∑ i, ∑ j, |Q i j|) : ℚ) : ℝ) * (∑ i, |l i|) ^ 2 := by
  rw [← Ellipsoid.aux_gram]
  exact Ellipsoid.checkClose_sound h l

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
