module

public import CORALean.Global.LinProg.Certify.Operations.RowFollows
public import CORALean.Global.LinProg.Certify.Theorems.RowSizeEqNorm
public import CORALean.Global.LinProg.Certify.Theorems.CertifySound

@[expose] public section

/-!
# A row proved to follow holds at every point of the program

Every point of the program satisfies `aᵀx ≤ v` for a `v` that is at most `b`, or, with a positive
tolerance only, exceeds `b` by the tolerance in the units of the row.

## Inputs
* `lp` – the program
* `tol` – the tolerance
* `a` – the coefficients of the row
* `b` – the offset of the row

## Hypotheses
* `h` – the row is proved to follow

## Conclusion
* a bound of the row over the program, and how it compares with the offset
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   29-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]

namespace LinProg


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The certificate of one cost is a certificate of that cost. -/
private theorem aux_certify_cost (lp : LinProg 𝕋) (c : Array 𝕋) {q : Array 𝕋 × LinProgCertificate 𝕋}
    (h : lp.certify [c] = .ok [q]) : -- --- CONCL ---
    q.1 = c := by -- --- PROOF ---
  unfold certify certifyExact at h
  simp only [List.map_cons, List.map_nil] at h
  cases hr : linprogFloat lp [c] with
  | error e => simp [hr, bind, Except.bind] at h
  | ok rs =>
    simp only [hr, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    simp only [List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, List.cons.injEq,
      and_true] at h
    rw [← h]

omit [ToRat 𝕋] in
/-- The cost of the negated coefficients is the negated value of the row. -/
private theorem aux_cost {n : ℕ} (a : Array 𝕋) (x : Fin n → ℝ) : -- --- CONCL ---
    costOf (a.map neg) x = -∑ j : Fin n, toReal (a.getD j zero) * x j := by -- --- PROOF ---
  rw [costOf, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : toReal ((a.map neg).getD j zero) = -toReal (a.getD j zero) := by
    by_cases hj : (j : ℕ) < a.size
    · simp [Array.getD, hj, toReal_neg]
    · simp [Array.getD, hj, toReal_zero]
  rw [this, neg_mul]


/-- The excess that passes, with the larger offset for the smaller one. -/
private theorem aux_near {tol v b : 𝕋} {n : ℕ} {a : Array 𝕋}
    (h : step_nearOffset tol (rowSize n a) v b = true) : -- --- CONCL ---
    toReal v ≤ toReal b + max (toReal tol) 0 *
      max ‖fun j : Fin n => toReal (a.getD j zero)‖ |toReal b| := by -- --- PROOF ---
  simp only [step_nearOffset, Bool.and_eq_true, decide_eq_true_eq] at h
  have ht := toReal_lt_of_ltStrict h.1
  rw [toReal_zero] at ht
  have hq := (Rat.cast_le (K := ℝ)).mpr h.2
  push_cast at hq
  simp only [ToRat.toReal_toRat, rowSize_eq_norm] at hq
  rw [max_eq_left ht.le]
  have := mul_le_mul_of_nonneg_left (max_le_max (le_refl ‖fun j : Fin n => toReal (a.getD j zero)‖)
    (min_le_right |toReal v| |toReal b|)) ht.le
  linarith


-- =======================================  MAIN THEOREM  ======================================= --

theorem rowFollows_sound {lp : LinProg 𝕋} {tol : 𝕋} {a : Array 𝕋} {b : 𝕋}
    (h : lp.rowFollows tol a b = true) : -- --- CONCL ---
    lp.Feasible = ∅ ∨ ∃ v : 𝕋,
      (∀ x ∈ lp.Feasible, ∑ j : Fin lp.n, toReal (a.getD j zero) * x j ≤ toReal v) ∧
        (le v b = true ∨
          toReal v ≤ toReal b + max (toReal tol) 0 *
            max ‖fun j : Fin lp.n => toReal (a.getD j zero)‖ |toReal b|) := by -- --- PROOF ---
  unfold rowFollows at h
  split at h
  · rename_i q hq
    have hs := certify_sound _ _ hq q (List.mem_singleton_self _)
    rw [Bool.or_eq_true] at h
    rcases h with he | hv
    · exact Or.inl (hs.2.2.2 he)
    -- the certified bound of the cost, read as one of the row
    · obtain ⟨v, hv, hle⟩ := (Option.any_eq_true _ _).mp hv
      refine Or.inr ⟨neg v, fun x hx => ?_, ((Bool.or_eq_true _ _).mp hle).imp id aux_near⟩
      have hlow := hs.1 v hv x hx
      rw [aux_certify_cost lp _ hq, aux_cost] at hlow
      rw [toReal_neg]
      linarith
  · exact absurd h (by simp)

end LinProg

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
