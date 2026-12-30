module

public import CORALean.ContDynamics.LinearSysDT.Operations.StripWidthsCoraFloat
public import CORALean.ContSet.Zonotope.Float.Theorems.Basic

@[expose] public section

/-!
# The widths of CORA.cpp's strips hold the noise

The half-width of the strip of an output is the radius of the box of `V`, summed upward, plus the
largest magnitude of its error box [1, Prop. 6].

## Inputs
* `V` – the noise zonotope
* `v` – a noise
* `i` – the output whose strip is bounded

## Hypotheses
* `hv` – the noise lies in `V`

## Conclusion
* the noise is within the half-width of the strip about the center of `V`

## References

* [1] [V. T. H. Le, C. Stoica, T. Alamo, E. F. Camacho and D. Dumur. "Zonotopic guaranteed state
      estimation for uncertain systems". Automatica,
      2013.](../../../../../references/2013/le-automatica-zonotopic-estimation.md)
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   29-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Matrix CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {p : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearSysDT.stripWidthsCoraFloat_le (V : Zonotope (Vec 𝕋 p)) {v : Vec ℝ p}
    (hv : v ∈ V.toSet) (i : Fin p) : -- --- CONCL ---
    |v i - toReal (V.c i)| ≤ toReal (LinearSysDT.stripWidthsCoraFloat V i) := by -- --- PROOF ---
  obtain ⟨β, e, hβ, he, rfl⟩ : ∃ (β : Fin V.h → ℝ) (e : Vec ℝ p), (∀ l, |β l| ≤ 1) ∧
      e ∈ V.I_error.toSet ∧ v = (toRealVec V.c + ∑ l, β l • toRealVec (V.G l)) + e := by
    obtain ⟨_, ⟨β, hβ, rfl⟩, e, he, rfl⟩ := hv
    exact ⟨β, e, hβ, he, rfl⟩
  -- the error and the generators, each within its bound
  have he' : |e i| ≤ toReal (V.I_error.normMag i) := by
    have h : toReal (V.I_error.inf i) ≤ e i ∧ e i ≤ toReal (V.I_error.sup i) := he i
    simp only [Interval.normMag, toReal_maximum, toReal_absolute]
    exact abs_le_max_abs_abs h.1 h.2
  have hG : |∑ l, β l * toReal (V.G l i)| ≤ toReal (sumUp fun l => absolute (V.G l i)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (sum_le_sumUp _))
    refine Finset.sum_le_sum fun l _ => ?_
    rw [toReal_absolute, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hβ l)
  refine le_trans ?_ ((add_le_add hG he').trans (add_le_addUp _ _))
  have : ((toRealVec V.c + ∑ l, β l • toRealVec (V.G l)) + e) i - toReal (V.c i) =
      ∑ l, β l * toReal (V.G l i) + e i := by
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, toRealVec]
    ring
  rw [this]
  exact abs_add_le _ _

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
