module

public import CORALean.ContSet.PolyZonotope.Float.Operations.ZeroCertified
public import CORALean.ContSet.PolyZonotope.Float.Theorems.NewtonTestTermsZero

@[expose] public section

/-!
# A certified candidate proves a common zero

The candidate, read as reals, or the zero of the Newton test.

## Inputs
* `F` – the polynomials, by their terms
* `a` – candidate
* `ind` – the variables that are free
* `C` – approximate inverse, row by row

## Hypotheses
* `h` – the certificate holds

## Conclusion
* a point of the box `[-1, 1]ᴺ` is a zero of every polynomial
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {N K : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem zeroCertified_sound {F : Fin K → List ((Fin N → ℕ) × ℚ)} {a : Array ℚ} {ind : Array ℕ}
    {C : Array (Array ℚ)} (h : zeroCertified F a ind C = true) : -- --- CONCL ---
    ∃ v : Fin N → ℝ, (∀ l, |v l| ≤ 1) ∧
      ∀ i, ((F i).map fun t => (t.2 : ℝ) * ∏ j, v j ^ t.1 j).sum = 0 := by -- --- PROOF ---
  rw [zeroCertified, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hbox, h0⟩ | h
  · refine ⟨fun l => ((a.getD l 0 : ℚ) : ℝ), fun l => ?_, fun i => ?_⟩
    · have := hbox l
      show |((a.getD l 0 : ℚ) : ℝ)| ≤ 1
      exact_mod_cast this
    have := congrArg (Rat.cast (K := ℝ)) (h0 i)
    simpa [Rat.cast_list_sum, Function.comp_def] using this
  -- by one of the radii
  · split_ifs at h
    · obtain ⟨r, -, hr⟩ := List.any_eq_true.mp h
      exact newtonTestTerms_zero hr

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
