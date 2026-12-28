module

public import CORALean.ContSet.Interval.Float.Operations.SinExtrema
public import CORALean.ContSet.Interval.Float.Theorems.CosExtremaReal

@[expose] public section

/-!
# `Interval.sinExtrema` holds every sine, at the reals

`sin x = cos (x - π / 2)`, so this is `Interval.mem_cosExtrema` on the shifted box. The rounding
of a float run is not covered.

## Inputs
* `I` – box
* `x` – point

## Hypotheses
* `hx` – `x` lies in `I`

## Conclusion
* the sines of `x` lie in the box
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open _root_.Real

variable {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Interval.mem_sinExtrema (I : Interval (Vec ℝ n)) (x : Vec ℝ n)
    (hx : x ∈ I.toSet) : -- --- CONCL ---
    (fun i => sin (x i))
      ∈ (I.sinExtrema cos (fun y => (⌈y⌉ : ℝ)) π).toSet := by -- --- PROOF ---
  -- the shifted point lies in the shifted box
  have h := Interval.mem_cosExtrema
    ⟨fun i => I.inf i + -(π / (1 + 1)), fun i => I.sup i + -(π / (1 + 1))⟩
    (fun i => x i + -(π / (1 + 1)))
    fun i => ⟨add_le_add (hx i).1 (le_refl _), add_le_add (hx i).2 (le_refl _)⟩
  have e : (fun i => cos (x i + -(π / (1 + 1)))) = fun i => sin (x i) := by
    funext i
    rw [← sub_eq_add_neg, one_add_one_eq_two, cos_sub_pi_div_two]
  rw [e] at h
  exact h

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
