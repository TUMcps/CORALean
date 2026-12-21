module

public import CORALean.Global.LinProg.Certify.Operations.OfHalfspaces
public import CORALean.Global.LinProg.Certify.Theorems.WithBoundRowsFeasible

@[expose] public section

/-!
# The program of a polytope and a box is that polytope and box

A point is feasible for `ofHalfspaces H lo up` exactly if it satisfies the rows `A x ≤ b`,
`Ae x = be` of `H` (a row per right-hand side, a missing entry read as `zero`) and the bounds `lo`,
`up` (none where a side is unbounded): what `certify` proves of that program is a statement about
the polytope and the box asked for.

## Inputs
* `H` – the rows of the polytope
* `lo` – the lower bounds
* `up` – the upper bounds
* `x` – a point

## Hypotheses
* `hn` – the polytope has a coordinate

## Conclusion
* `x` is feasible for the program iff it satisfies the rows of `H` and the bounds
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
/-- Entry `(i, j)` of rows flattened by index is the row's entry. -/
private theorem aux_flat_getD {n m i j : ℕ} (A : Array (Array 𝕋)) (hn : 0 < n) (hi : i < m)
    (hj : j < n) : -- --- CONCL ---
    ((List.range (m * n)).toArray.map fun k => (A.getD (k / n) #[]).getD (k % n) zero).getD
      (i * n + j) zero = (A.getD i #[]).getD j zero := by -- --- PROOF ---
  have hk : i * n + j < m * n := by nlinarith
  have hdiv : (i * n + j) / n = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hj, Nat.zero_add]
  have hmod : (i * n + j) % n = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  simp [Array.getD, hk, hdiv, hmod]

omit [SoundFloatArithmetic 𝕋] in
/-- Rows flattened by index count as the right-hand sides, given a coordinate. -/
private theorem aux_rows {n m : ℕ} (A : Array (Array 𝕋)) (hn : 0 < n) : -- --- CONCL ---
    (if ((List.range (m * n)).toArray.map fun k =>
        (A.getD (k / n) #[]).getD (k % n) zero).isEmpty then 0 else m) = m := by -- --- PROOF ---
  split_ifs with h
  · simp only [Array.isEmpty_iff_size_eq_zero, Array.size_map, List.size_toArray,
      List.length_range] at h
    rcases Nat.mul_eq_zero.mp h with h | h
    · exact h.symm
    · omega
  · rfl


-- =======================================  MAIN THEOREM  ======================================= --

theorem ofHalfspaces_feasible (H : HalfspaceRows 𝕋) (lo up : Array (Option 𝕋)) (hn : 0 < H.n)
    (x : Fin H.n → ℝ) : -- --- CONCL ---
    x ∈ (ofHalfspaces H lo up).Feasible ↔
      ((∀ i : Fin H.b.size, ∑ j : Fin H.n, toReal ((H.A.getD i #[]).getD j zero) * x j ≤
          toReal (H.b.getD i zero)) ∧
        (∀ i : Fin H.be.size, ∑ j : Fin H.n, toReal ((H.Ae.getD i #[]).getD j zero) * x j =
          toReal (H.be.getD i zero)) ∧
        ∀ j : Fin H.n, (∀ l, lo.getD j none = some l → toReal l ≤ x j) ∧
          ∀ u, up.getD j none = some u → x j ≤ toReal u) := by -- --- PROOF ---
  -- the program before its bounds become rows
  let flat := fun (A : Array (Array 𝕋)) (m : ℕ) => (List.range (m * H.n)).toArray.map fun k =>
    (A.getD (k / H.n) #[]).getD (k % H.n) zero
  let base : LinProg 𝕋 :=
    { n := H.n, f := #[], Aineq := flat H.A H.b.size, bineq := H.b,
      Aeq := flat H.Ae H.be.size, beq := H.be, lb := #[], ub := #[] }
  refine (withBoundRows_feasible base lo up hn x).trans ?_
  -- the rows of the program are `H`'s, by index
  refine and_congr ?_ (and_congr ?_ Iff.rfl)
  · rw [Fin.forall_iff, Fin.forall_iff]
    refine forall_congr' fun i => ?_
    rw [show base.rowsIneq = H.b.size from aux_rows (m := H.b.size) H.A hn]
    refine forall_congr' fun hi => ?_
    have hrow : ∀ j : Fin H.n,
        base.Aineq.getD (i * base.n + j) zero = (H.A.getD i #[]).getD j zero :=
      fun j => aux_flat_getD H.A hn hi j.isLt
    simp only [ineqAt, hrow]
    rfl
  -- the equality rows, the same way
  · rw [Fin.forall_iff, Fin.forall_iff]
    refine forall_congr' fun i => ?_
    rw [show base.rowsEq = H.be.size from aux_rows (m := H.be.size) H.Ae hn]
    refine forall_congr' fun hi => ?_
    have hrow : ∀ j : Fin H.n,
        base.Aeq.getD (i * base.n + j) zero = (H.Ae.getD i #[]).getD j zero :=
      fun j => aux_flat_getD H.Ae hn hi j.isLt
    simp only [eqAt, hrow]
    rfl

end LinProg

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
