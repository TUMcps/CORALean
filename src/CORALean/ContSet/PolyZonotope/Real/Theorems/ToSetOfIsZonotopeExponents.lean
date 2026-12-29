module

public import CORALean.ContSet.PolyZonotope.Real.Operations.IsZonotopeExponents
public import CORALean.ContSet.PolyZonotope.Real.PolyZonotope

@[expose] public section

/-!
# With distinct unit exponents a polynomial zonotope is the zonotope of all its generators

So a point of the zonotope `(c, [G G_I])` is a point of the polynomial zonotope and conversely: a
membership that is decided for the zonotope holds for the polynomial zonotope.

## Inputs
* `pZ` – polynomial zonotope

## Hypotheses
* `h` – the exponents pass `isZonotopeExponents`

## Conclusion
* the set is `{c + Σ αᵢ Gᵢ + Σ βⱼ G_Iⱼ | |αᵢ|, |βⱼ| ≤ 1}`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Real

variable {α : Type} [AddCommGroup α] [Module ℝ α]


-- =======================================  MAIN THEOREM  ======================================= --

theorem PolyZonotope.toSet_of_isZonotopeExponents (pZ : PolyZonotope α)
    (h : PolyZonotope.isZonotopeExponents pZ.E = true) : -- --- CONCL ---
    pZ.toSet = {x | ∃ a : Fin pZ.h → ℝ, ∃ β : Fin pZ.q → ℝ, (∀ i, |a i| ≤ 1) ∧ (∀ j, |β j| ≤ 1)
      ∧ x = pZ.c + ∑ i, a i • pZ.G i + ∑ j, β j • pZ.GI j} := by -- --- PROOF ---
  -- the two properties of the exponents
  simp only [PolyZonotope.isZonotopeExponents, Bool.and_eq_true, Bool.or_eq_true,
    List.all_eq_true, List.any_eq_true, List.mem_finRange, true_and, true_implies, beq_iff_eq] at h
  have hcol : ∀ i, ∃ k, pZ.E k i = 1 ∧ ∀ k', k' ≠ k → pZ.E k' i = 0 := fun i => by
    obtain ⟨k, hk, hz⟩ := h.1 i
    exact ⟨k, hk, fun k' hne => (hz k').resolve_left hne⟩
  have hrow : ∀ k i i', pZ.E k i ≠ 0 → pZ.E k i' ≠ 0 → i = i' := fun k i i' h0 h1 =>
    (h.2 k i i').elim (fun h' => (h'.elim h0 h1).elim) id
  -- the factor of each generator, a different one for each
  choose f hf hz using hcol
  have finj : Function.Injective f := fun i i' e =>
    hrow (f i) i i' (by simp [hf i]) (by simp [e, hf i'])
  have hmono : ∀ (a : Fin pZ.p → ℝ) (i : Fin pZ.h),
      PolyZonotope.monomial pZ.E a i = a (f i) := fun a i => by
    rw [PolyZonotope.monomial, Finset.prod_eq_single (f i)]
    · rw [hf i, pow_one]
    · intro k _ hk
      rw [hz i k hk, pow_zero]
    · exact fun hk => absurd (Finset.mem_univ _) hk
  ext x
  constructor
  -- the monomials are coefficients
  · rintro ⟨a, β, ha, hβ, rfl⟩
    exact ⟨fun i => a (f i), β, fun i => ha _, hβ, by simp only [hmono]⟩
  -- the coefficients are factors, the other factors zero
  · rintro ⟨a, β, ha, hβ, rfl⟩
    refine ⟨Function.extend f a 0, β, fun k => ?_, hβ, ?_⟩
    · by_cases hk : ∃ i, f i = k
      · obtain ⟨i, rfl⟩ := hk
        rw [finj.extend_apply]
        exact ha i
      · rw [Function.extend_apply' _ _ _ hk]
        simp
    · simp only [hmono, finj.extend_apply]

end CORALean.Real


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
