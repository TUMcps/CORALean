module

public import CORALean.Global.LinProg.Certify.Definitions.Feasible
public import CORALean.Global.LinProg.Certify.Operations.ScaleRows
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The scaling of the rows keeps the program

A row times a positive number, exactly, holds for the same points, an equality too. The cost and
the bounds are those of the program, so the optimum is the same.

## Inputs
* `lp` – program
* `keep` – largest coefficient of a row that stays

## Hypotheses
* none

## Conclusion
* the scaled program has the same feasible points
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.LinProg

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The exponent of a row scales it exactly. -/
private theorem aux_exact (keep : ℚ) {m n : ℕ} (A : ℕ → ℕ → 𝕋) (b : Array 𝕋) {i : ℕ}
    (hi : i < m) : -- --- CONCL ---
    let e := (step_scaleExponents keep m n A b).getD i 0
    toReal (step_ldexp e (b.getD i zero)) = toReal (b.getD i zero) * 2 ^ e ∧
      ∀ j < n, toReal (step_ldexp e (A i j)) = toReal (A i j) * 2 ^ e := by -- --- PROOF ---
  intro e
  have cast : ∀ {x y : 𝕋} {e : ℤ}, ToRat.toRat y = ToRat.toRat x * 2 ^ e →
      toReal y = toReal x * 2 ^ e := fun {x y e} h => by
    rw [← ToRat.toReal_toRat, ← ToRat.toReal_toRat x, h]
    push_cast
    rfl
  have he : e = if (b.getD i zero :: (List.range n).map (A i)).all fun x => ToRat.toRat
      (step_ldexp (step_scaleExponent keep (((List.range n).map (A i)).map ToRat.toRat)
        (ToRat.toRat (b.getD i zero))) x) = ToRat.toRat x * 2 ^ step_scaleExponent keep
        (((List.range n).map (A i)).map ToRat.toRat) (ToRat.toRat (b.getD i zero))
      then step_scaleExponent keep (((List.range n).map (A i)).map ToRat.toRat)
        (ToRat.toRat (b.getD i zero)) else 0 := by
    simp only [e, step_scaleExponents, Array.getD, Array.size_ofFn, hi, dif_pos,
      Array.getInternal_eq_getElem, Array.getElem_ofFn]
  -- an exponent is kept only where every entry is exact
  rw [he]
  split_ifs with h
  · rw [List.all_eq_true] at h
    refine ⟨cast (of_decide_eq_true (h _ List.mem_cons_self)), fun j hj => cast
      (of_decide_eq_true (h _ (List.mem_cons_of_mem _ (List.mem_map_of_mem
          (List.mem_range.mpr hj)))))⟩
  · simp [step_ldexp]

omit [SoundFloatArithmetic 𝕋] [ToRat 𝕋] in
/-- An entry of an array built by index. -/
private theorem aux_range {N : ℕ} (f : ℕ → 𝕋) {k : ℕ} (hk : k < N) :
    ((Array.range N).map f).getD k zero = f k := by
  simp [Array.getD, hk]


-- =======================================  MAIN THEOREM  ======================================= --

theorem scaleRows_feasible (lp : LinProg 𝕋) (keep : ℚ) : -- --- CONCL ---
    (lp.scaleRows keep).Feasible = lp.Feasible := by -- --- PROOF ---
  -- an entry of row `i`, column `j`
  have idx : ∀ {m i j : ℕ}, i < m → j < lp.n → i * lp.n + j < m * lp.n ∧
      (i * lp.n + j) / lp.n = i ∧ (i * lp.n + j) % lp.n = j := by
    intro m i j hi hj
    have hn : 0 < lp.n := by omega
    refine ⟨?_, ?_, ?_⟩
    · calc i * lp.n + j < i * lp.n + lp.n := by omega
        _ = (i + 1) * lp.n := by ring
        _ ≤ m * lp.n := Nat.mul_le_mul_right _ hi
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hj, Nat.zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  by_cases hn : lp.n = 0
  · rcases lp with ⟨n, f, Ai, bi, Ae, be, lb, ub⟩
    obtain rfl : n = 0 := hn
    rfl
  -- the rows are as many
  have rows : ∀ {m : ℕ} (f g : ℕ → 𝕋), (if ((Array.range (m * lp.n)).map f).isEmpty then 0
      else ((Array.range m).map g).size) = m := by
    intro m f g
    split_ifs with h
    · rw [Array.isEmpty_iff_size_eq_zero, Array.size_map, Array.size_range] at h
      exact ((Nat.mul_eq_zero.mp h).resolve_right hn).symm
    · rw [Array.size_map, Array.size_range]
  -- a row scaled is the row times the power of two
  have row : ∀ {m : ℕ} (A : ℕ → ℕ → 𝕋) (b : Array 𝕋) (x : Fin lp.n → ℝ) {i : ℕ}, i < m →
      let G := step_scaleExponents keep m lp.n A b
      ∑ j : Fin lp.n, toReal (((Array.range (m * lp.n)).map fun k =>
        step_ldexp (G.getD (k / lp.n) 0) (A (k / lp.n) (k % lp.n))).getD (i * lp.n + j) zero) *
            x j =
          2 ^ G.getD i 0 * ∑ j : Fin lp.n, toReal (A i j) * x j ∧
      toReal (((Array.range m).map fun i => step_ldexp (G.getD i 0) (b.getD i zero)).getD i zero) =
          2 ^ G.getD i 0 * toReal (b.getD i zero) := by
    intro m A b x i hi G
    obtain ⟨h1, h2⟩ := aux_exact keep A b hi
    constructor
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      obtain ⟨k1, k2, k3⟩ := idx hi j.isLt
      rw [aux_range _ k1, k2, k3, h2 j j.isLt]
      ring
    · rw [aux_range _ hi, h1, mul_comm]
  have hp : ∀ e : ℤ, (0 : ℝ) < 2 ^ e := fun e => zpow_pos two_pos e
  -- the program scaled has as many rows
  have hI : (lp.scaleRows keep).rowsIneq = lp.rowsIneq := by
    simp only [scaleRows, if_neg hn, rowsIneq]
    exact rows (m := lp.rowsIneq) _ _
  have hE : (lp.scaleRows keep).rowsEq = lp.rowsEq := by
    simp only [scaleRows, if_neg hn, rowsEq]
    exact rows (m := lp.rowsEq) _ _
  ext x
  refine and_congr ?_ (and_congr ?_ Iff.rfl)
  · -- an inequality times a positive number
    have key : ∀ i < lp.rowsIneq, (∑ j : Fin lp.n, toReal ((lp.scaleRows keep).ineqAt i j) * x j ≤
        toReal ((lp.scaleRows keep).bineq.getD i zero)) ↔
          ∑ j : Fin lp.n, toReal (lp.ineqAt i j) * x j ≤ toReal (lp.bineq.getD i zero) := by
      intro i hi
      obtain ⟨h1, h2⟩ := row lp.ineqAt lp.bineq x hi
      simp only [scaleRows, if_neg hn, ineqAt] at h1 h2 ⊢
      rw [h1, h2, mul_le_mul_iff_right₀ (hp _)]
    exact ⟨fun h i => (key i i.2).mp (h ⟨i, by rw [hI]; exact i.2⟩),
      fun h i => (key i (hI ▸ i.2)).mpr (h ⟨i, hI ▸ i.2⟩)⟩
  · -- an equality times a number that is not zero
    have key : ∀ i < lp.rowsEq, (∑ j : Fin lp.n, toReal ((lp.scaleRows keep).eqAt i j) * x j =
        toReal ((lp.scaleRows keep).beq.getD i zero)) ↔
          ∑ j : Fin lp.n, toReal (lp.eqAt i j) * x j = toReal (lp.beq.getD i zero) := by
      intro i hi
      obtain ⟨h1, h2⟩ := row lp.eqAt lp.beq x hi
      simp only [scaleRows, if_neg hn, eqAt] at h1 h2 ⊢
      rw [h1, h2, mul_right_inj' (hp _).ne']
    exact ⟨fun h i => (key i i.2).mp (h ⟨i, by rw [hE]; exact i.2⟩),
      fun h i => (key i (hE ▸ i.2)).mpr (h ⟨i, hE ▸ i.2⟩)⟩

end CORALean.LinProg


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
