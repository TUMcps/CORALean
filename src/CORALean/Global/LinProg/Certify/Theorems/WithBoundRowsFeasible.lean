module

public import CORALean.Global.LinProg.Certify.Operations.WithBoundRows
public import CORALean.Global.LinProg.Certify.Definitions.Feasible
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The bounds as rows describe the program with those bounds

A point is feasible for `lp.withBoundRows lo up` exactly if it satisfies the rows of `lp` and the
bounds `lo`, `up` (none where a side is unbounded), whatever `lp`'s own `lb` and `ub`: what
`certify` proves of the program handed to the solver is a statement about the program asked for.

## Inputs
* `lp` – the program
* `lo` – the lower bounds
* `up` – the upper bounds
* `x` – a point

## Hypotheses
* `hn` – the program has a variable

## Conclusion
* `x` is feasible for the program with the bounds as rows iff it satisfies `lp`'s rows and
  the bounds
-/

-- Authors:       Claude Opus 5.5
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]

namespace LinProg


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

omit [SoundFloatArithmetic 𝕋] in
/-- An entry of an array built by `List.range`. -/
private theorem aux_getD_range {N : ℕ} (f : ℕ → 𝕋) {k : ℕ} (hk : k < N) :
    ((List.range N).toArray.map f).getD k zero = f k := by
  simp [Array.getD, hk]

/-- A row with one entry `s` at column `c` reads `s xc`. -/
private theorem aux_sum_single {n c : ℕ} (hc : c < n) (s : 𝕋) (x : Fin n → ℝ) : -- --- CONCL ---
    ∑ j : Fin n, toReal (if (j : ℕ) = c then s else zero) * x j =
      toReal s * x ⟨c, hc⟩ := by -- --- PROOF ---
  rw [Finset.sum_eq_single ⟨c, hc⟩]
  · simp
  · intro j _ hj
    have : (j : ℕ) ≠ c := fun h => hj (Fin.ext h)
    simp [this, toReal_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h


omit [SoundFloatArithmetic 𝕋] in
/-- The bound rows are the lower sides `(j, -1, -loⱼ)` and the upper sides `(j, 1, upⱼ)`. -/
private theorem aux_mem_boundRows {n : ℕ} {lo up : Array (Option 𝕋)}
    {e : ℕ × 𝕋 × 𝕋} : -- --- CONCL ---
    e ∈ (step_boundRows n lo up).toList ↔
      (∃ j < n, ∃ l, lo.getD j none = some l ∧ e = (j, neg one, neg l)) ∨
        ∃ j < n, ∃ u, up.getD j none = some u ∧ e = (j, one, u) := by -- --- PROOF ---
  simp only [step_boundRows, List.toList_toArray, List.mem_append, List.mem_filterMap,
    List.mem_range, Option.map_eq_some_iff]
  constructor
  · rintro (⟨j, hj, l, hl, rfl⟩ | ⟨j, hj, u, hu, rfl⟩)
    · exact Or.inl ⟨j, hj, l, hl, rfl⟩
    · exact Or.inr ⟨j, hj, u, hu, rfl⟩
  · rintro (⟨j, hj, l, hl, rfl⟩ | ⟨j, hj, u, hu, rfl⟩)
    · exact Or.inl ⟨j, hj, l, hl, rfl⟩
    · exact Or.inr ⟨j, hj, u, hu, rfl⟩


-- =======================================  MAIN THEOREM  ======================================= --

theorem withBoundRows_feasible (lp : LinProg 𝕋) (lo up : Array (Option 𝕋)) (hn : 0 < lp.n)
    (x : Fin lp.n → ℝ) : -- --- CONCL ---
    x ∈ (lp.withBoundRows lo up).Feasible ↔
      ((∀ i : Fin lp.rowsIneq, ∑ j : Fin lp.n, toReal (lp.ineqAt i j) * x j ≤
          toReal (lp.bineq.getD i zero)) ∧
        (∀ i : Fin lp.rowsEq, ∑ j : Fin lp.n, toReal (lp.eqAt i j) * x j =
          toReal (lp.beq.getD i zero)) ∧
        ∀ j : Fin lp.n, (∀ l, lo.getD j none = some l → toReal l ≤ x j) ∧
          ∀ u, up.getD j none = some u → x j ≤ toReal u) := by -- --- PROOF ---
  set B := step_boundRows lp.n lo up with hB
  set m := lp.rowsIneq with hm
  -- the rows of the program handed to the solver: `lp`'s, then the bound rows
  have hAsize : (lp.withBoundRows lo up).Aineq.size = (m + B.size) * lp.n := by
    simp only [withBoundRows, Array.size_map, List.size_toArray, List.length_range]
    rfl
  have hbsize : (lp.withBoundRows lo up).bineq.size = m + B.size := by
    simp only [withBoundRows, Array.size_map, List.size_toArray, List.length_range]
    rfl
  have hsize : (lp.withBoundRows lo up).rowsIneq = m + B.size := by
    show (if (lp.withBoundRows lo up).Aineq.isEmpty then 0
      else (lp.withBoundRows lo up).bineq.size) = m + B.size
    rw [hbsize]
    split_ifs with h
    · rw [Array.isEmpty_iff_size_eq_zero, hAsize] at h
      rcases Nat.mul_eq_zero.mp h with h | h
      · exact h.symm
      · omega
    · rfl
  -- an entry of the new rows: `lp`'s below `m`, the bound row's above
  have hA : ∀ i < m + B.size, ∀ j < lp.n, (lp.withBoundRows lo up).ineqAt i j =
      if i < m then lp.ineqAt i j else match B[i - m]? with
        | some (c, s, _) => if j = c then s else zero
        | none => zero := by
    intro i hi j hj
    -- entry `i * n + j` is row `i`, column `j`
    have hk : i * lp.n + j < (m + B.size) * lp.n := by nlinarith
    have hdiv : (i * lp.n + j) / lp.n = i := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hj, Nat.zero_add]
    have hmod : (i * lp.n + j) % lp.n = j := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
    simp only [ineqAt, withBoundRows]
    rw [aux_getD_range _ hk, hdiv, hmod]
    rfl
  -- a right-hand side of the new rows, the same way
  have hb : ∀ i < m + B.size, (lp.withBoundRows lo up).bineq.getD i zero =
      if i < m then lp.bineq.getD i zero else match B[i - m]? with
        | some (_, _, r) => r
        | none => zero := by
    intro i hi
    simp only [withBoundRows]
    rw [aux_getD_range _ hi]
    rfl
  -- a bound row `(c, s, r)` of `B` reads `s x_c ≤ r`
  have hrow : ∀ t (ht : t < B.size), ∃ hc : B[t].1 < lp.n,
      (∑ j : Fin lp.n, toReal ((lp.withBoundRows lo up).ineqAt (m + t) j) * x j ≤
        toReal ((lp.withBoundRows lo up).bineq.getD (m + t) zero)) ↔
        toReal B[t].2.1 * x ⟨B[t].1, hc⟩ ≤ toReal B[t].2.2 := by
    intro t ht
    have hmem : B[t] ∈ (step_boundRows lp.n lo up).toList := Array.getElem_mem_toList ht
    have hc : B[t].1 < lp.n := by
      rcases aux_mem_boundRows.mp hmem with ⟨j, hj, _, _, he⟩ | ⟨j, hj, _, _, he⟩ <;> rw [he] <;>
        exact hj
    refine ⟨hc, ?_⟩
    have hget : B[m + t - m]? = some B[t] := by
      rw [Nat.add_sub_cancel_left]
      exact Array.getElem?_eq_getElem ht
    have hsum : ∀ j : Fin lp.n, (lp.withBoundRows lo up).ineqAt (m + t) j =
        if (j : ℕ) = B[t].1 then B[t].2.1 else zero := by
      intro j
      rw [hA (m + t) (by omega) j j.isLt, if_neg (by omega), hget]
    simp only [hsum, aux_sum_single hc, hb (m + t) (by omega), if_neg (Nat.not_lt.mpr
      (Nat.le_add_right m t)), hget]
  -- the new program has no `lb` and no `ub`
  have hlo : ∀ j, (lp.withBoundRows lo up).lowerAt j = none := fun j => by
    simp [lowerAt, withBoundRows]
  have hup : ∀ j, (lp.withBoundRows lo up).upperAt j = none := fun j => by
    simp [upperAt, withBoundRows]
  -- the bound row of each finite side, and the side of each bound row
  have hfind : ∀ e ∈ B.toList, ∃ t, ∃ ht : t < B.size, B[t] = e := fun e he => by
    obtain ⟨t, ht, h⟩ := List.getElem_of_mem he
    exact ⟨t, by simpa using ht, by simpa using h⟩
  -- `lp`'s rows are the first `m` rows
  have hold : ∀ i < m, ∀ j : Fin lp.n,
      (lp.withBoundRows lo up).ineqAt i j = lp.ineqAt i j := fun i hi j => by
    rw [hA i (by omega) j j.isLt, if_pos hi]
  have hbold : ∀ i < m, (lp.withBoundRows lo up).bineq.getD i zero = lp.bineq.getD i zero :=
    fun i hi => by rw [hb i (by omega), if_pos hi]
  simp only [Feasible, hlo, hup, reduceCtorEq, false_implies, implies_true,
    and_true]
  constructor
  · rintro ⟨hI, hE⟩
    refine ⟨fun i => ?_, hE, fun j => ⟨fun l hl => ?_, fun u hu => ?_⟩⟩
    · have h := hI ⟨i, by rw [hsize]; omega⟩
      rw [hbold i i.isLt] at h
      calc ∑ j : Fin lp.n, toReal (lp.ineqAt i j) * x j
          = ∑ j : Fin lp.n, toReal ((lp.withBoundRows lo up).ineqAt i j) * x j :=
            Finset.sum_congr rfl fun j _ => by rw [hold i i.isLt j]
        _ ≤ _ := h
    · -- the lower side of `j` is a row
      obtain ⟨t, ht, hBt⟩ := hfind _ (aux_mem_boundRows.mpr (Or.inl ⟨j, j.isLt, l, hl, rfl⟩))
      obtain ⟨hc, hiff⟩ := hrow t ht
      have h := hiff.mp (hI ⟨m + t, by rw [hsize]; omega⟩)
      have hx : x ⟨B[t].1, hc⟩ = x j := congrArg x (Fin.ext (by simp [hBt]))
      rw [hx, hBt, toReal_neg, toReal_neg, toReal_one] at h
      linarith
    · -- the upper side of `j` is a row
      obtain ⟨t, ht, hBt⟩ := hfind _ (aux_mem_boundRows.mpr (Or.inr ⟨j, j.isLt, u, hu, rfl⟩))
      obtain ⟨hc, hiff⟩ := hrow t ht
      have h := hiff.mp (hI ⟨m + t, by rw [hsize]; omega⟩)
      have hx : x ⟨B[t].1, hc⟩ = x j := congrArg x (Fin.ext (by simp [hBt]))
      rw [hx, hBt, toReal_one] at h
      linarith
  · rintro ⟨hI, hE, hBnd⟩
    refine ⟨fun i => ?_, hE⟩
    have hi : (i : ℕ) < m + B.size := hsize ▸ i.isLt
    by_cases him : (i : ℕ) < m
    · rw [hbold i him]
      calc ∑ j : Fin lp.n, toReal ((lp.withBoundRows lo up).ineqAt i j) * x j
          = ∑ j : Fin lp.n, toReal (lp.ineqAt i j) * x j :=
            Finset.sum_congr rfl fun j _ => by rw [hold i him j]
        _ ≤ _ := hI ⟨i, him⟩
    · -- a bound row: its side holds
      obtain ⟨t, hit⟩ : ∃ t, (i : ℕ) = m + t := ⟨i - m, by omega⟩
      have ht : t < B.size := by omega
      obtain ⟨hc, hiff⟩ := hrow t ht
      rw [hit]
      refine hiff.mpr ?_
      rcases aux_mem_boundRows.mp (Array.getElem_mem_toList ht) with
        ⟨j, hj, l, hl, he⟩ | ⟨j, hj, u, hu, he⟩
      · have hx : x ⟨B[t].1, hc⟩ = x ⟨j, hj⟩ := congrArg x (Fin.ext (by simp [he]))
        have h := (hBnd ⟨j, hj⟩).1 l hl
        rw [hx, he, toReal_neg, toReal_neg, toReal_one]
        linarith
      · have hx : x ⟨B[t].1, hc⟩ = x ⟨j, hj⟩ := congrArg x (Fin.ext (by simp [he]))
        have h := (hBnd ⟨j, hj⟩).2 u hu
        rw [hx, he, toReal_one]
        linarith

end LinProg

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
