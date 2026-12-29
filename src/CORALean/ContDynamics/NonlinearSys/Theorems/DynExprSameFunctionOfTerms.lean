module

public import CORALean.ContDynamics.NonlinearSys.Definitions.DynExprWithin
public import CORALean.ContDynamics.NonlinearSys.Operations.DynExprSameFunction
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprSameFunctionNear
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprTermsEval

@[expose] public section

/-!
# Terms that agree up to a tolerance are polynomials that do

The terms of an expression are a polynomial, and the comparison of the coefficients of all terms of
two expressions is that of the coefficients of the two polynomials.

## Inputs
* `t` – the tolerance
* `f` – the first expression
* `g` – the second expression
* `k` – the number of operations that count as variables
* `A` – those of `f`
* `B` – those of `g`

## Hypotheses
* `hA` – `A` has `k` operations
* `hB` – `B` has `k` operations
* `parts` – the operations are parts of the two expressions
* `within` – they agree one by one up to the tolerance

## Conclusion
* if the coefficients of all terms agree up to the tolerance, so do the two expressions
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The exponents as those of a monomial. Not computable: Mathlib's finitely supported functions. -/
private noncomputable def aux_exponents (N : ℕ) (e : Array ℕ) : Fin N →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => e.getD i 0

/-- The terms as a polynomial. Not computable: Mathlib's polynomials. -/
private noncomputable def aux_polynomial (N : ℕ) (s : List (Array ℕ × ℚ)) :
    MvPolynomial (Fin N) ℝ :=
  (s.map fun t => MvPolynomial.monomial (aux_exponents N t.1) (t.2 : ℝ)).sum

/-- Its value is that of the terms. -/
private theorem aux_polynomial_eval {N : ℕ} (v : Fin N → ℝ)
    (s : List (Array ℕ × ℚ)) : -- --- CONCL ---
    MvPolynomial.eval v (aux_polynomial N s) =
      (s.map fun t => (t.2 : ℝ) * ∏ i, v i ^ t.1.getD i 0).sum := by -- --- PROOF ---
  induction s with
  | nil => simp [aux_polynomial]
  | cons t s ih =>
    simp only [aux_polynomial, List.map_cons, List.sum_cons, map_add] at ih ⊢
    rw [ih, MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ fun i => pow_zero _]
    simp [aux_exponents]

/-- Its coefficients are sums over the terms with the same exponents. -/
private theorem aux_polynomial_coeff {N : ℕ} (s : List (Array ℕ × ℚ))
    (e : Array ℕ) : -- --- CONCL ---
    (aux_polynomial N s).coeff (aux_exponents N e) =
      (DynExpr.step_coefficient N s e : ℝ) := by -- --- PROOF ---
  have hiff : ∀ a : Array ℕ, ((List.finRange N).all fun i => a.getD i 0 == e.getD i 0) = true ↔
      aux_exponents N a = aux_exponents N e := fun a => by
    simp [aux_exponents, funext_iff]
  induction s with
  | nil => simp [aux_polynomial, DynExpr.step_coefficient]
  | cons t s ih =>
    simp only [aux_polynomial, List.map_cons, List.sum_cons, MvPolynomial.coeff_add,
      DynExpr.step_coefficient, List.filter_cons, MvPolynomial.coeff_monomial] at ih ⊢
    rw [ih]
    by_cases h : aux_exponents N t.1 = aux_exponents N e
    · rw [if_pos h, if_pos ((hiff _).mpr h)]
      simp
    · rw [if_neg h, if_neg fun hc => h ((hiff _).mp hc), zero_add]

/-- A coefficient of a monomial that no term has. -/
private theorem aux_polynomial_missing {N : ℕ} {s : List (Array ℕ × ℚ)} {e : Fin N →₀ ℕ}
    (h : ∀ t ∈ s, aux_exponents N t.1 ≠ e) : -- --- CONCL ---
    (aux_polynomial N s).coeff e = 0 := by -- --- PROOF ---
  induction s with
  | nil => simp [aux_polynomial]
  | cons t s ih =>
    simp only [aux_polynomial, List.map_cons, List.sum_cons, MvPolynomial.coeff_add] at ih ⊢
    rw [ih fun p hp => h p (List.mem_cons_of_mem _ hp), MvPolynomial.coeff_monomial,
      if_neg (h t List.mem_cons_self), zero_add]


-- =======================================  MAIN THEOREM  ======================================= --

theorem DynExpr.sameFunction_of_terms {t : ℚ} {f g : DynExpr 𝕋} {k : ℕ} {A B : List (DynExpr 𝕋)}
    (hA : A.length = k) (hB : B.length = k)
    (parts : ∀ i (hi : i < k), (A[i] ∈ f.parts ∨ A[i] ∈ g.parts) ∧
      (B[i] ∈ f.parts ∨ B[i] ∈ g.parts))
    (within : ∀ i (hi : i < k), IsWithin n m (max (t : ℝ) 0) A[i] B[i]) : -- --- CONCL ---
    ∀ s ∈ f.terms n m A, ∀ l ∈ g.terms n m B, step_close (n + m + k) t s l = true →
      f.IsWithin n m (max (t : ℝ) 0) g := by -- --- PROOF ---
  intro s hs l hl h
  -- each expression is the polynomial of its terms
  have hp : ∀ {f : DynExpr 𝕋} {A : List (DynExpr 𝕋)} (hA : A.length = k) {s : List (Array ℕ × ℚ)},
      f.terms n m A = some s → ∀ (x : Vec ℝ n) (u : Vec ℝ m), f.eval x u = MvPolynomial.eval
        (Fin.append (Fin.append x u) fun i : Fin k => (A[i] : DynExpr 𝕋).eval x u)
          (aux_polynomial (n + m + k) s) := fun hA s hs x u => by
    subst hA
    rw [aux_polynomial_eval, DynExpr.terms_eval _ x u s hs]
    rfl
  refine IsWithin.polynomial (fun i : Fin k => A[i]) (fun i : Fin k => B[i]) _ _
    (fun i => parts i i.isLt) (fun i => within i i.isLt) (hp hA hs) (hp hB hl) fun e => ?_
  simp only [step_close, List.all_eq_true, List.mem_append] at h
  -- a monomial of one of the terms, or of none
  by_cases he : ∃ p, (p ∈ s ∨ p ∈ l) ∧ aux_exponents (n + m + k) p.1 = e
  · obtain ⟨p, hm, rfl⟩ := he
    rw [aux_polynomial_coeff, aux_polynomial_coeff]
    exact sameFunction_near (h p hm)
  · push Not at he
    rw [aux_polynomial_missing fun p hm => he p (Or.inl hm),
      aux_polynomial_missing fun p hm => he p (Or.inr hm)]
    exact Or.inl (by simp)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
