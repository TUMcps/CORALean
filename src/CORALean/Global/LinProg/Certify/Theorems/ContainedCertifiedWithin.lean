module

public import CORALean.Global.LinProg.Certify.Definitions.RowsWithin
public import CORALean.Global.LinProg.Certify.Operations.ContainedCertified
public import CORALean.Global.LinProg.Certify.Theorems.OfHalfspacesFeasible
public import CORALean.Global.LinProg.Certify.Theorems.RowFollowsSound

@[expose] public section

/-!
# A polytope proved to lie in another one at a tolerance

At any tolerance the answer `true` says that every point of the inner polytope is one of the outer
one with its rows enlarged by the tolerance (`HalfspaceRows.enlarged`), whatever the solver
returned. A tolerance that is not positive counts as zero.

## Inputs
* `tol` – the tolerance
* `S` – the rows of the outer polytope
* `P` – the rows of the inner polytope

## Hypotheses
* `hS` – `S` has an offset per inequality
* `hSe` – `S` has an offset per equality
* `hP` – `P` has an offset per inequality
* `hPe` – `P` has an offset per equality
* `h` – the answer is `true`

## Conclusion
* the two have as many coordinates and every point of `P` is one of the enlarged `S`
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]

namespace LinProg


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

omit [SoundFloatArithmetic 𝕋] [ToRat 𝕋] in
/-- What holds of every inequality holds of the rows, of the equalities and of their negations. -/
private theorem aux_blocks (H : HalfspaceRows 𝕋) (hb : H.b.size = H.A.size)
    (hbe : H.be.size = H.Ae.size) {p : Array 𝕋 → 𝕋 → Prop}
    (h : ∀ i < H.equalityToInequalityFloat.1.size,
      p (H.equalityToInequalityFloat.1.getD i #[])
        (H.equalityToInequalityFloat.2.getD i zero)) : -- --- CONCL ---
    (∀ i < H.A.size, p (H.A.getD i #[]) (H.b.getD i zero)) ∧
      ∀ i < H.Ae.size, p (H.Ae.getD i #[]) (H.be.getD i zero) ∧
        p ((H.Ae.getD i #[]).map neg) (neg (H.be.getD i zero)) := by -- --- PROOF ---
  -- an entry of two arrays one after the other
  have happ : ∀ {α : Type} (u v : Array α) (i : ℕ) (d : α),
      (u ++ v).getD i d = if i < u.size then u.getD i d else v.getD (i - u.size) d := by
    intro α u v i d
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_append]
    split_ifs <;> rfl
  simp only [HalfspaceRows.equalityToInequalityFloat, Array.size_append, Array.size_map] at h
  -- each block read at its offset
  refine ⟨fun i hi => ?_, fun i hi => ⟨?_, ?_⟩⟩
  · have := h i (by omega)
    rwa [happ, happ, happ (H.b ++ H.be), happ H.b, if_pos (by simp; omega), if_pos hi,
      if_pos (by simp; omega), if_pos (by omega)] at this
  · have := h (H.A.size + i) (by omega)
    rw [happ, happ, happ (H.b ++ H.be), happ H.b, if_pos (by simp; omega), if_neg (by omega),
      if_pos (by simp; omega), if_neg (by omega)] at this
    simpa [hb] using this
  · have := h (H.A.size + H.Ae.size + i) (by omega)
    rw [happ, happ (H.b ++ H.be), if_neg (by simp), if_neg (by simp; omega)] at this
    have hk : H.A.size + H.Ae.size + i - (H.b ++ H.be).size = i := by simp; omega
    have hk' : H.A.size + H.Ae.size + i - (H.A ++ H.Ae).size = i := by simp
    rw [hk, hk'] at this
    simpa [Array.getD, hi, hbe ▸ hi] using this

omit [ToRat 𝕋] in
/-- The value of a negated row, and what a tolerance adds to it. -/
private theorem aux_negated {n : ℕ} (a : Array 𝕋) (b : 𝕋) (x : Fin n → ℝ) : -- --- CONCL ---
    HalfspaceRows.rowValue (a.map neg) x = -HalfspaceRows.rowValue a x ∧
      LinProg.rowSlack (a.map neg) (neg b) x =
        LinProg.rowSlack a b x := by -- --- PROOF ---
  have h : ∀ j : ℕ, toReal ((a.map neg).getD j zero) = -toReal (a.getD j zero) := fun j => by
    by_cases hj : j < a.size
    · simp [Array.getD, hj, toReal_neg]
    · simp [Array.getD, hj, toReal_zero]
  constructor
  · simp only [HalfspaceRows.rowValue, h, neg_mul, Finset.sum_neg_distrib]
  · have : (fun j : Fin n => -toReal (a.getD j zero)) = -fun j : Fin n => toReal (a.getD j zero) :=
      rfl
    simp only [LinProg.rowSlack, h, toReal_neg, abs_neg, this, norm_neg]

/-- A row that `H` has up to the tolerance holds at its points, enlarged by it. -/
private theorem aux_hasRow {tol : 𝕋} {H : HalfspaceRows 𝕋} {a : Array 𝕋} {b : 𝕋}
    {x : Fin H.n → ℝ} (h : step_hasRow tol H a b = true)
    (hx : ∀ i < H.equalityToInequalityFloat.1.size,
      HalfspaceRows.rowValue (H.equalityToInequalityFloat.1.getD i #[]) x ≤
        toReal (H.equalityToInequalityFloat.2.getD i zero)) : -- --- CONCL ---
    HalfspaceRows.rowValue a x ≤
      toReal b + max (toReal tol) 0 * LinProg.rowSlack a b x := by -- --- PROOF ---
  simp only [step_hasRow, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range,
    List.all_eq_true] at h
  obtain ⟨⟨ht, hm⟩, k, hk, ⟨hm', hq⟩, ha⟩ := h
  have ht := toReal_lt_of_ltStrict ht
  rw [toReal_zero] at ht
  have hrow := hx k hk
  generalize H.equalityToInequalityFloat.1.getD k #[] = a' at *
  generalize H.equalityToInequalityFloat.2.getD k zero = b' at *
  -- the tests as real numbers
  replace hm := (Rat.cast_lt (K := ℝ)).mpr hm
  replace hm' := (Rat.cast_lt (K := ℝ)).mpr hm'
  replace hq := (Rat.cast_le (K := ℝ)).mpr hq
  replace ha := fun j hj => (Rat.cast_le (K := ℝ)).mpr (ha j hj)
  push_cast at hm hm' hq ha
  simp only [ToRat.toReal_toRat] at hq ha
  rw [max_eq_left ht.le, LinProg.rowSlack, ← rowSize_eq_norm]
  set t := toReal tol
  set m : ℝ := ((rowSize H.n a : ℚ) : ℝ)
  set m' : ℝ := ((rowSize H.n a' : ℚ) : ℝ)
  -- the values of the two rows, in the same units
  have hv : m' * HalfspaceRows.rowValue a x - m * HalfspaceRows.rowValue a' x ≤
      t * (m * m') * ∑ j, |x j| := by
    simp only [HalfspaceRows.rowValue, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    calc _ = (toReal (a.getD j zero) * m' - toReal (a'.getD j zero) * m) * x j := by ring
      _ ≤ |toReal (a.getD j zero) * m' - toReal (a'.getD j zero) * m| * |x j| := by
        rw [← abs_mul]
        exact le_abs_self _
      _ ≤ _ := mul_le_mul_of_nonneg_right (ha j j.isLt) (abs_nonneg _)
  -- and of the offsets
  have ho : toReal b' * m ≤ toReal b * m' + t * (max m |toReal b| * m') := by
    have h1 := (neg_abs_le (toReal b * m' - toReal b' * m)).trans' (neg_le_neg hq)
    have h2 : max (m * m') (min (|toReal b| * m') (|toReal b'| * m)) ≤ max m |toReal b| * m' := by
      rw [max_mul_of_nonneg _ _ hm'.le]
      exact max_le_max le_rfl (min_le_left _ _)
    have := mul_le_mul_of_nonneg_left h2 ht.le
    linarith
  have := mul_le_mul_of_nonneg_left hrow hm.le
  refine le_of_mul_le_mul_left ?_ hm'
  calc _ ≤ m * toReal b' + t * (m * m') * ∑ j, |x j| := by linarith
    _ ≤ _ := by linarith


-- =======================================  MAIN THEOREM  ======================================= --

theorem containedCertified_within {tol : 𝕋} {S P : HalfspaceRows 𝕋}
    (hS : S.b.size = S.A.size) (hSe : S.be.size = S.Ae.size)
    (hP : P.b.size = P.A.size) (hPe : P.be.size = P.Ae.size)
    (h : containedCertified tol S P = true) : -- --- CONCL ---
    S.n = P.n ∧ P.toSet P.n ⊆ S.enlarged (max (toReal tol) 0) P.n := by -- --- PROOF ---
  simp only [containedCertified, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true] at h
  obtain ⟨⟨hn, hdim⟩, hrow⟩ := h
  refine ⟨hdim, fun x hx => ?_⟩
  -- a point of `P` is one of its program and holds its rows, the equalities as two
  have hfeas : x ∈ (ofHalfspaces P #[] #[]).Feasible := by
    refine (ofHalfspaces_feasible P #[] #[] hn x).mpr ⟨fun i => ?_, fun i => ?_, by simp⟩
    · exact hx.1 i (hP ▸ i.isLt)
    · exact hx.2 i (hPe ▸ i.isLt)
  have hx' := hx
  rw [← P.equalityToInequalityFloat_exact P.n hP hPe] at hx'
  -- so every row of `S` holds up to the tolerance
  have key := aux_blocks S hS hSe (p := fun a b => HalfspaceRows.rowValue a x ≤
    toReal b + max (toReal tol) 0 * LinProg.rowSlack a b x) fun i hi => by
      rcases hrow i hi with hr | hf
      · exact aux_hasRow hr hx'.1
      · rcases rowFollows_sound hf with he | ⟨v, hv, hle⟩
        · exact absurd hfeas (by rw [he]; exact Set.notMem_empty _)
        -- a proved value and its excess
        · refine (hv x hfeas).trans ?_
          have h0 := mul_nonneg (le_max_right (toReal tol) 0) (mul_nonneg
            (norm_nonneg fun j : Fin P.n =>
              toReal ((S.equalityToInequalityFloat.1.getD i #[]).getD j zero))
            (Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => abs_nonneg (x j)))
          rw [LinProg.rowSlack, mul_add]
          rcases hle with hle | hle
          · have := toReal_le_of_le hle
            have := mul_nonneg (le_max_right (toReal tol) 0) ((norm_nonneg fun j : Fin P.n =>
              toReal ((S.equalityToInequalityFloat.1.getD i #[]).getD j zero)).trans
                (le_max_left _ |toReal (S.equalityToInequalityFloat.2.getD i zero)|))
            linarith
          · replace hle : toReal v ≤ toReal (S.equalityToInequalityFloat.2.getD i zero) +
              max (toReal tol) 0 * max ‖fun j : Fin P.n =>
                toReal ((S.equalityToInequalityFloat.1.getD i #[]).getD j zero)‖
                  |toReal (S.equalityToInequalityFloat.2.getD i zero)| := hle
            linarith
  refine ⟨key.1, fun i hi => abs_le.mpr ⟨?_, ?_⟩⟩
  -- an equality both ways
  · have := (key.2 i hi).2
    rw [(aux_negated _ (S.be.getD i zero) x).1, (aux_negated _ (S.be.getD i zero) x).2,
      toReal_neg] at this
    linarith
  · have := (key.2 i hi).1
    linarith

end LinProg

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
