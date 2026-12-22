module

public import CORALean.Global.Float.FloatOps
public import CORALean.Global.StepOf
public import CORALean.Global.SparseMatrixData
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# CORA.cpp's sparse matrix, in its order

CORA.cpp's `SparseMatrix`: compressed rows from coordinates sorted by row, then column, equal ones
summed in the order given (a sum of zero stays stored); the product with a vector from the first or
the last entry; the transpose; a column appended; the quadratic-form bound
`max_i (M_ii + ½ Σ_{j≠i} (|M_ij| + |M_ji|))`, merged over `M` and `Mᵀ` from the last column down.
Proved: entries and products rounded up, the dense matrix, transpose and appended column exact,
and `xᵀ M x ≤ quadBoundUp · ‖x‖²` for the stored matrix `M`.

## Inputs
* `A` – the sparse matrix
* `x` – a vector, `u` – the column appended

## Output
* the matrix, the product or the bound, in the scalar's rounding
-/

-- Authors:       Claude Sonnet 5.5
-- Written:       17-December-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋]


namespace SparseMatrixFloat


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The entries by row, then column; equal coordinates keep their order. -/
@[step_of sparseMatrixFloat]
def step_sortedFloat (i j : Array Nat) (v : Array 𝕋) : List (Nat × Nat × 𝕋) :=
  (List.range i.size).map (fun k => (i.getD k 0, j.getD k 0, v.getD k zero)) |>.mergeSort
    fun a b => decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2.1 ≤ b.2.1))

/-- The compressed rows of the sorted entries; equal coordinates are summed in order. -/
@[step_of sparseMatrixFloat]
def step_compressFloat (rows cols : Nat) (entries : List (Nat × Nat × 𝕋)) : SparseMatrixData 𝕋 :=
  let init : Array Nat × Array Nat × Array 𝕋 × Option (Nat × Nat) :=
    (Array.replicate (rows + 1) 0, #[], #[], none)
  let (counts, columns, values, _) := entries.foldl
    (fun (counts, columns, values, prev) (r, c, x) =>
      if prev == some (r, c) then
        (counts, columns, values.modify (values.size - 1) (addUp · x), prev)
      else (counts.modify (r + 1) (· + 1), columns.push c, values.push x, some (r, c))) init
  -- the running sum of the counts
  let rowStart := (List.range rows).foldl (fun (s : Array Nat) r =>
    s.set! (r + 1) (s.getD r 0 + s.getD (r + 1) 0)) counts
  { rows, cols, rowStart, columns, values }

/-- The entries of row `r` as the range of their positions. -/
@[step_of sparseMatrixFloat]
def step_rangeFloat (A : SparseMatrixData 𝕋) (r : Nat) : List Nat :=
  List.range (A.rowStart.getD (r + 1) 0 - A.rowStart.getD r 0) |>.map (· + A.rowStart.getD r 0)

/-- The absolute value as CORA.cpp takes it: `-a` where `a ≤ -a`, else the larger of `a`, `-a`
(so `|0|` is `-0`). -/
@[step_of SparseMatrixData.quadBoundUpFloat]
def step_absoluteFloat (a : 𝕋) : 𝕋 := if le a (neg a) then neg a else maximum a (neg a)

/-- The larger of two bounds; where neither comparison answers (a NaN), their maximum plus
`(a - a) + (b - b)`, which is zero for numbers. -/
@[step_of SparseMatrixData.quadBoundUpFloat]
def step_largerFloat (row bound : 𝕋) : 𝕋 :=
  if le row bound then bound else if ltStrict bound row then row
  else addUp (maximum row bound) (addUp (addUp row (neg row)) (addUp bound (neg bound)))

/-- The bound of row `i`: the diagonal and half the sum over the other columns, merging the entries
of row `i` of `M` and of `Mᵀ` by column from the largest. -/
@[step_of SparseMatrixData.quadBoundUpFloat]
def step_rowBoundFloat (M T : SparseMatrixData 𝕋) (i : Nat) : 𝕋 :=
  let a0 := M.rowStart.getD i 0
  let b0 := T.rowStart.getD i 0
  let steps := (M.rowStart.getD (i + 1) 0 - a0) + (T.rowStart.getD (i + 1) 0 - b0)
  let (diagonal, sum, _, _) := (List.range steps).foldl (fun (diagonal, sum, a, b) _ =>
    if a ≤ a0 ∧ b ≤ b0 then (diagonal, sum, a, b) else
    -- the largest column left in either row
    let ja : Option Nat := if a > a0 then some (M.columns.getD (a - 1) 0) else none
    let jb : Option Nat := if b > b0 then some (T.columns.getD (b - 1) 0) else none
    let j := max (ja.getD 0) (jb.getD 0)
    let useA := ja == some j
    let useB := jb == some j
    let mij := if useA then M.values.getD (a - 1) zero else zero
    let mji := if useB then T.values.getD (b - 1) zero else zero
    let a' := if useA then a - 1 else a
    let b' := if useB then b - 1 else b
    if j == i then (mij, sum, a', b')
    else (diagonal, addUp (addUp (step_absoluteFloat mij) (step_absoluteFloat mji)) sum, a', b'))
    (zero, zero, M.rowStart.getD (i + 1) 0, T.rowStart.getD (i + 1) 0)
  addUp diagonal (half sum)


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- Coordinates in the order of the compressed rows. -/
private def aux_lt (a b : ℕ × ℕ × 𝕋) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2.1 < b.2.1)

/-- Coordinates in that order, or equal. -/
private def aux_le (a b : ℕ × ℕ × 𝕋) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2.1 ≤ b.2.1)

/-- The entries of a list after adding `e`: summed into the last if it has `e`'s coordinates. -/
private def aux_merge (M : List (ℕ × ℕ × 𝕋)) (e : ℕ × ℕ × 𝕋) : List (ℕ × ℕ × 𝕋) :=
  match M.getLast? with
  | some l => if (l.1, l.2.1) = (e.1, e.2.1) then M.dropLast ++ [(l.1, l.2.1, addUp l.2.2 e.2.2)]
      else M ++ [e]
  | none => M ++ [e]

/-- The number of entries in every row, counted one place up. -/
private def aux_counts (rows : ℕ) (M : List (ℕ × ℕ × 𝕋)) : Array ℕ :=
  ((List.range (rows + 1)).map fun i => M.countP fun l => l.1 + 1 == i).toArray

omit [FloatOps 𝕋] in
/-- One more entry counts one more in its row. -/
private theorem aux_counts_append (rows : ℕ) (M : List (ℕ × ℕ × 𝕋)) (e : ℕ × ℕ × 𝕋) :
    aux_counts rows (M ++ [e]) = (aux_counts rows M).modify (e.1 + 1) (· + 1) := by
  refine Array.ext (by simp [aux_counts]) fun i h1 h2 => ?_
  simp only [aux_counts, Array.getElem_modify, List.getElem_toArray, List.getElem_map,
    List.getElem_range, List.countP_append, List.countP_singleton, beq_iff_eq]
  split_ifs <;> omega

/-- The state of the compression after the entries `M`. -/
private def aux_state (rows : ℕ) (M : List (ℕ × ℕ × 𝕋)) :
    Array ℕ × Array ℕ × Array 𝕋 × Option (ℕ × ℕ) :=
  (aux_counts rows M, (M.map fun l => l.2.1).toArray, (M.map fun l => l.2.2).toArray,
    M.getLast?.map fun l => (l.1, l.2.1))

/-- A step of the compression is a step of `aux_merge`. -/
private theorem aux_state_step (rows : ℕ) (M : List (ℕ × ℕ × 𝕋)) (e : ℕ × ℕ × 𝕋) : -- --- CONCL ---
    (if (aux_state rows M).2.2.2 == some (e.1, e.2.1) then
      ((aux_state rows M).1, (aux_state rows M).2.1,
        (aux_state rows M).2.2.1.modify ((aux_state rows M).2.2.1.size - 1) (addUp · e.2.2),
        (aux_state rows M).2.2.2)
    else ((aux_state rows M).1.modify (e.1 + 1) (· + 1), (aux_state rows M).2.1.push e.2.1,
      (aux_state rows M).2.2.1.push e.2.2, some (e.1, e.2.1))) =
      aux_state rows (aux_merge M e) := by -- --- PROOF ---
  have happend : (aux_counts rows M).modify (e.1 + 1) (· + 1) = aux_counts rows (M ++ [e]) :=
    (aux_counts_append rows M e).symm
  rcases List.eq_nil_or_concat M with rfl | ⟨N, l, rfl⟩
  · simp [aux_state, aux_merge, happend]
  rw [List.concat_eq_append] at happend ⊢
  by_cases h : (l.1, l.2.1) = (e.1, e.2.1)
  · have e1 : aux_merge (N ++ [l]) e = N ++ [(l.1, l.2.1, addUp l.2.2 e.2.2)] := by
      simp [aux_merge, h]
    have hc : aux_counts rows (N ++ [(l.1, l.2.1, addUp l.2.2 e.2.2)]) =
        aux_counts rows (N ++ [l]) := by
      rw [aux_counts_append, aux_counts_append]
    -- the last value takes the sum
    have hv : ((N ++ [l]).map fun l => l.2.2).toArray.modify
        (((N ++ [l]).map fun l => l.2.2).toArray.size - 1) (addUp · e.2.2) =
        ((N ++ [(l.1, l.2.1, addUp l.2.2 e.2.2)]).map fun l => l.2.2).toArray := by
      refine Array.ext (by simp) fun i h1 h2 => ?_
      simp only [Array.getElem_modify, List.getElem_toArray, List.getElem_map,
        List.getElem_append, List.size_toArray, List.length_map, List.length_append,
        List.length_singleton, Nat.add_sub_cancel]
      simp only [Array.size_modify, List.size_toArray, List.length_map, List.length_append,
        List.length_singleton] at h1
      split_ifs with h3 h4 h4 <;> first | rfl | omega | simp
    -- the counts and columns stay
    rw [e1, if_pos (by simp [aux_state, h])]
    simp only [aux_state, hc, hv]
    simp
  · have e1 : aux_merge (N ++ [l]) e = N ++ [l] ++ [e] := by
      unfold aux_merge
      rw [List.getLast?_concat]
      exact if_neg h
    rw [e1, if_neg (by simpa [aux_state] using h)]
    simp only [aux_state, happend, List.map_append, List.getLast?_concat]
    simp

/-- The fold of the compression, from the state of `M`. -/
private theorem aux_fold (rows : ℕ) (E M : List (ℕ × ℕ × 𝕋)) : -- --- CONCL ---
    E.foldl (fun (counts, columns, values, prev) (r, c, x) =>
      if prev == some (r, c) then
        (counts, columns, values.modify (values.size - 1) (addUp · x), prev)
      else (counts.modify (r + 1) (· + 1), columns.push c, values.push x, some (r, c)))
      (aux_state rows M) = aux_state rows (E.foldl aux_merge M) := by -- --- PROOF ---
  induction E generalizing M with
  | nil => rfl
  | cons e E ih =>
    rw [List.foldl_cons, List.foldl_cons, ← ih]
    exact congrArg (List.foldl _ · E) (aux_state_step rows M e)

omit [FloatOps 𝕋] in
/-- The running sum of the counts counts the entries of the earlier rows. -/
private theorem aux_prefix (rows : ℕ) (M : List (ℕ × ℕ × 𝕋)) (k : ℕ)
    (hk : k ≤ rows) : -- --- CONCL ---
    (List.range k).foldl (fun (s : Array ℕ) r => s.set! (r + 1) (s.getD r 0 + s.getD (r + 1) 0))
      (aux_counts rows M) = ((List.range (rows + 1)).map fun i =>
        if i ≤ k then M.countP (fun l => decide (l.1 < i))
        else M.countP fun l => l.1 + 1 == i).toArray := by -- --- PROOF ---
  have hsplit : ∀ n, M.countP (fun l => decide (l.1 < n + 1)) =
      M.countP (fun l => decide (l.1 < n)) + M.countP fun l => l.1 + 1 == n + 1 := by
    intro n
    induction M with
    | nil => rfl
    | cons a M ih =>
      simp only [List.countP_cons, ih, decide_eq_true_eq, beq_iff_eq]
      split_ifs <;> omega
  -- induction over the rows summed
  induction k with
  | zero =>
    refine Array.ext (by simp [aux_counts]) fun i h1 h2 => ?_
    simp only [List.range_zero, List.foldl_nil, aux_counts, List.getElem_toArray,
      List.getElem_map, List.getElem_range]
    split_ifs with h
    · obtain rfl : i = 0 := by omega
      simp
    · rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, ih (by omega)]
    simp only [List.foldl_cons, List.foldl_nil, Array.set!_eq_setIfInBounds]
    have hget : ∀ (f : ℕ → ℕ) (j : ℕ), j < rows + 1 →
        ((List.range (rows + 1)).map f).toArray.getD j 0 = f j := fun f j hj => by
      simp [Array.getD, hj]
    -- entry `k + 1` becomes the count below `k + 1`
    have e1 := hget (fun i => if i ≤ k then M.countP (fun l => decide (l.1 < i))
      else M.countP fun l => l.1 + 1 == i) k (by omega)
    have e2 := hget (fun i => if i ≤ k then M.countP (fun l => decide (l.1 < i))
      else M.countP fun l => l.1 + 1 == i) (k + 1) (by omega)
    rw [e1, e2, if_pos le_rfl, if_neg (Nat.not_succ_le_self k), ← hsplit,
      List.setIfInBounds_toArray]
    refine congrArg List.toArray (List.ext_getElem (by simp) fun i h1 h2 => ?_)
    simp only [List.getElem_set, List.getElem_map, List.getElem_range]
    split_ifs <;> first | rfl | omega | (subst_vars; rfl)

omit [FloatOps 𝕋] in
/-- A list sorted by row splits at any row. -/
private theorem aux_split (M : List (ℕ × ℕ × 𝕋)) (hM : M.Pairwise fun a b => a.1 ≤ b.1)
    (r : ℕ) : -- --- CONCL ---
    M = M.filter (fun l => decide (l.1 < r)) ++ M.filter fun l => !decide (l.1 <
        r) := by -- --- PROOF ---
  induction M with
  | nil => rfl
  | cons a M ih =>
    rw [List.pairwise_cons] at hM
    by_cases h : a.1 < r
    · simp only [List.filter_cons, h, decide_true, if_true, Bool.not_true, Bool.false_eq_true,
        if_false, List.cons_append, ← ih hM.2]
    -- a head at or above row `r`: nothing below it follows
    · have h1 : M.filter (fun l => decide (l.1 < r)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb
        have := hM.1 b hb
        simp only [decide_eq_true_eq]
        omega
      have h2 : M.filter (fun l => !decide (l.1 < r)) = M := by
        rw [List.filter_eq_self]
        intro b hb
        have := hM.1 b hb
        simp only [Bool.not_eq_true', decide_eq_false_iff_not]
        omega
      simp [h, h1, h2]

omit [FloatOps 𝕋] in
/-- The rows below `r + 1` are those below `r`, then row `r`. -/
private theorem aux_below (M : List (ℕ × ℕ × 𝕋)) (hM : M.Pairwise fun a b => a.1 ≤ b.1)
    (r : ℕ) : -- --- CONCL ---
    M.filter (fun l => decide (l.1 < r + 1)) =
      M.filter (fun l => decide (l.1 < r)) ++ M.filter fun l => decide (l.1 =
        r) := by -- --- PROOF ---
  have h := aux_split (M.filter fun l => decide (l.1 < r + 1)) (hM.filter _) r
  rw [List.filter_filter, List.filter_filter] at h
  refine h.trans (congrArg₂ (· ++ ·) (List.filter_congr fun a _ => ?_)
    (List.filter_congr fun a _ => ?_)) <;>
  · rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    omega

omit [FloatOps 𝕋] in
/-- The rows of a list sorted by row, one after the other, are the list. -/
private theorem aux_rows (M : List (ℕ × ℕ × 𝕋)) (hM : M.Pairwise fun a b => a.1 ≤ b.1) (n : ℕ)
    (hn : ∀ l ∈ M, l.1 < n) : -- --- CONCL ---
    (List.range n).flatMap (fun r => M.filter fun l => decide (l.1 = r)) = M := by -- --- PROOF ---
  have h : ∀ k, (List.range k).flatMap (fun r => M.filter fun l => decide (l.1 = r)) =
      M.filter fun l => decide (l.1 < k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [List.range_succ, List.flatMap_append, ih, aux_below M hM]; simp
  rw [h, List.filter_eq_self]
  simpa using hn

/-- The middle of three lists, read by position. -/
private theorem aux_segment {α β : Type} (P F Q : List α) (d : α) (g : α → β) : -- --- CONCL ---
    (List.range F.length).map (fun k => g ((P ++ F ++ Q)[P.length + k]?.getD d)) = F.map
        g := by -- --- PROOF ---
  refine List.ext_getElem (by simp) fun k h1 h2 => ?_
  have hk : k < F.length := by simpa using h1
  have e : (P ++ F ++ Q)[P.length + k]? = some F[k] := by
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left, List.getElem?_eq_getElem hk]
  simp only [List.getElem_range, e, Option.getD_some, List.getElem_map]

/-- The coordinates given, with their values, in the order given. -/
private def aux_inputs (i j : Array ℕ) (v : Array 𝕋) : List (ℕ × ℕ × 𝕋) :=
  (List.range i.size).map fun k => (i.getD k 0, j.getD k 0, v.getD k zero)

/-- Where each row starts: the number of entries of the rows below. -/
private def aux_starts (rows : ℕ) (M : List (ℕ × ℕ × 𝕋)) : Array ℕ :=
  ((List.range (rows + 1)).map fun n => M.countP fun l => decide (l.1 < n)).toArray

/-- The sorted entries of the coordinates. -/
private theorem aux_sorted (i j : Array ℕ) (v : Array 𝕋) : -- --- CONCL ---
    (step_sortedFloat i j v).Perm
      ((List.range i.size).map fun k => (i.getD k 0, j.getD k 0, v.getD k zero)) ∧
      (step_sortedFloat i j v).Pairwise aux_le := by -- --- PROOF ---
  refine ⟨List.mergeSort_perm _ _, ?_⟩
  refine List.Pairwise.imp (R := fun a b => decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2.1 ≤ b.2.1))
    = true)
    (fun h => by simp only [decide_eq_true_eq] at h; exact h) (List.pairwise_mergeSort ?_ ?_ _)
  · intro a b c h1 h2
    simp only [decide_eq_true_eq] at h1 h2 ⊢
    omega
  · intro a b
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega

/-- The sum of the values at coordinates `(r, c)`. -/
private def aux_sum [SoundFloatArithmetic 𝕋] (r c : ℕ) (M : List (ℕ × ℕ × 𝕋)) : ℝ :=
  ((M.filter fun l => decide (l.1 = r ∧ l.2.1 = c)).map fun l => toReal l.2.2).sum

/-- What merging sorted entries gives: strictly sorted entries of the same coordinates, their sums
rounded up, and the entries themselves where no coordinate repeats. -/
private theorem aux_merged [SoundFloatArithmetic 𝕋] (E : List (ℕ × ℕ × 𝕋))
    (hE : E.Pairwise aux_le) : -- --- CONCL ---
    (E.foldl aux_merge []).Pairwise aux_lt ∧
      (∀ l ∈ E.foldl aux_merge [], ∃ e ∈ E, e.1 = l.1 ∧ e.2.1 = l.2.1) ∧
      (∀ r c, aux_sum r c E ≤ aux_sum r c (E.foldl aux_merge [])) ∧
      ((E.map fun e => (e.1, e.2.1)).Nodup → E.foldl aux_merge [] = E) := by -- --- PROOF ---
  induction E using List.reverseRecOn with
  | nil => simp [aux_sum]
  | append_singleton E e ih =>
    rw [List.pairwise_append] at hE
    obtain ⟨hlt, hmem, hsum, hnd⟩ := ih hE.1
    have hle : ∀ l ∈ E.foldl aux_merge [], aux_le l e := fun l hl => by
      obtain ⟨e', he', h1, h2⟩ := hmem l hl
      have := hE.2.2 e' he' e (List.mem_singleton_self e)
      unfold aux_le at this ⊢
      rwa [h1, h2] at this
    have happ : ∀ r c (A B : List (ℕ × ℕ × 𝕋)),
        aux_sum r c (A ++ B) = aux_sum r c A + aux_sum r c B := fun r c A B => by
      simp [aux_sum, List.filter_append]
    -- no repeated coordinate before means none among the earlier entries
    have hnd' : ((E ++ [e]).map fun e => (e.1, e.2.1)).Nodup →
        (E.map fun e => (e.1, e.2.1)).Nodup ∧ ∀ a ∈ E, (a.1, a.2.1) ≠ (e.1, e.2.1) := by
      rw [List.map_append, List.nodup_append]
      exact fun h => ⟨h.1, fun a ha => h.2.2 _ (List.mem_map_of_mem ha) _ (by simp)⟩
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    generalize hM : E.foldl aux_merge [] = M at hlt hmem hsum hnd hle ⊢
    -- nothing merged yet, or a last entry `l`
    rcases List.eq_nil_or_concat M with rfl | ⟨N, l, rfl⟩
    · have e1 : aux_merge [] e = [e] := rfl
      rw [e1]
      refine ⟨List.pairwise_singleton _ _, fun l hl => ?_, fun r c => ?_, fun h => ?_⟩
      · obtain rfl := List.mem_singleton.mp hl
        exact ⟨l, by simp, rfl, rfl⟩
      · have h0 : aux_sum r c E ≤ 0 := hsum r c
        rw [happ]
        linarith
      · rw [← hnd (hnd' h).1]
        rfl
    rw [List.concat_eq_append] at *
    rw [List.pairwise_append] at hlt
    have hl : l ∈ N ++ [l] := by simp
    -- `e` repeats the coordinates of `l`
    by_cases h : (l.1, l.2.1) = (e.1, e.2.1)
    · have e1 : aux_merge (N ++ [l]) e = N ++ [(l.1, l.2.1, addUp l.2.2 e.2.2)] := by
        simp [aux_merge, h]
      rw [e1]
      refine ⟨?_, fun x hx => ?_, fun r c => ?_, fun hn => ?_⟩
      · rw [List.pairwise_append]
        exact ⟨hlt.1, List.pairwise_singleton _ _, fun a ha b hb => by
          obtain rfl := List.mem_singleton.mp hb
          exact hlt.2.2 a ha l (List.mem_singleton_self l)⟩
      · rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨e', he', h'⟩ := hmem x (List.mem_append_left _ hx)
          exact ⟨e', List.mem_append_left _ he', h'⟩
        · obtain rfl := List.mem_singleton.mp hx
          obtain ⟨e', he', h'⟩ := hmem l hl
          exact ⟨e', List.mem_append_left _ he', h'⟩
      -- the sum at a coordinate is rounded up
      · have hstep : aux_sum r c [l] + aux_sum r c [e] ≤
            aux_sum r c [(l.1, l.2.1, addUp l.2.2 e.2.2)] := by
          have h1 : l.1 = e.1 := (Prod.mk.inj h).1
          have h2 : l.2.1 = e.2.1 := (Prod.mk.inj h).2
          simp only [aux_sum, List.filter_cons, List.filter_nil, ← h1, ← h2]
          split_ifs
          · simpa using add_le_addUp l.2.2 e.2.2
          · simp
        have := hsum r c
        rw [happ] at this ⊢
        rw [happ]
        linarith
      · -- a repeated coordinate
        obtain ⟨e', he', h1, h2⟩ := hmem l hl
        exact absurd (by rw [h1, h2]; exact h) ((hnd' hn).2 e' he')
    · have e1 : aux_merge (N ++ [l]) e = N ++ [l] ++ [e] := by
        unfold aux_merge
        rw [List.getLast?_concat]
        exact if_neg h
      rw [e1]
      have hle' : aux_lt l e := by
        have h1 := hle l hl
        unfold aux_le at h1
        unfold aux_lt
        rcases h1 with h1 | ⟨h1, h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨h1, lt_of_le_of_ne h2 fun h3 => h (by rw [h1, h3])⟩
      -- `e` is new: it comes after every entry
      refine ⟨?_, fun x hx => ?_, fun r c => ?_, fun hn => ?_⟩
      · rw [List.pairwise_append]
        refine ⟨List.pairwise_append.mpr hlt, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
        obtain rfl := List.mem_singleton.mp hb
        rcases List.mem_append.mp ha with ha | ha
        · have h1 := hlt.2.2 a ha l (List.mem_singleton_self l)
          unfold aux_lt at h1 hle' ⊢
          omega
        · obtain rfl := List.mem_singleton.mp ha
          exact hle'
      · rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨e', he', h'⟩ := hmem x hx
          exact ⟨e', List.mem_append_left _ he', h'⟩
        · obtain rfl := List.mem_singleton.mp hx
          exact ⟨x, by simp, rfl, rfl⟩
      -- the sums grow by the value of `e`
      · have := hsum r c
        rw [happ _ _ E, happ _ _ (N ++ [l])]
        linarith
      · rw [hnd (hnd' hn).1]

/-- The entries of row `r`: column and value, in order. -/
private def aux_row (A : SparseMatrixData 𝕋) (r : ℕ) : List (ℕ × 𝕋) :=
  (step_rangeFloat A r).map fun k => (A.columns.getD k 0, A.values.getD k zero)

/-- The compressed rows of the coordinates are the merged entries, row by row. -/
private theorem aux_canon [SoundFloatArithmetic 𝕋] (rows cols : ℕ) (i j : Array ℕ) (v : Array 𝕋)
    (hi : ∀ k < i.size, i.getD k 0 < rows) (hj : ∀ k < i.size, j.getD k 0 < cols)
    (A : SparseMatrixData 𝕋)
    (hA : A = step_compressFloat rows cols (step_sortedFloat i j v)) : -- --- CONCL ---
    ∃ M : List (ℕ × ℕ × 𝕋), M.Pairwise aux_lt ∧ (∀ l ∈ M, l.1 < rows ∧ l.2.1 < cols) ∧
      (∀ r c, aux_sum r c (aux_inputs i j v) ≤ aux_sum r c M) ∧
      (((List.range i.size).map fun k => (i.getD k 0, j.getD k 0)).Nodup →
        M.Perm (aux_inputs i j v)) ∧
      A.rows = rows ∧
      A.cols = cols ∧ A.columns = (M.map fun l => l.2.1).toArray ∧
      A.values = (M.map fun l => l.2.2).toArray ∧
      A.rowStart = aux_starts rows M ∧
      ∀ r < rows, aux_row A r =
        (M.filter fun l => decide (l.1 = r)).map fun l => (l.2.1, l.2.2) := by -- --- PROOF ---
  subst hA
  obtain ⟨hperm, hsorted⟩ := aux_sorted i j v
  change (step_sortedFloat i j v).Perm (aux_inputs i j v) at hperm
  unfold aux_inputs at hperm ⊢
  set E := step_sortedFloat i j v
  obtain ⟨hlt, hmem, hsum, hnd⟩ := aux_merged E hsorted
  set M := E.foldl aux_merge [] with hMdef
  -- every coordinate is one of the inputs
  have hbound : ∀ l ∈ M, l.1 < rows ∧ l.2.1 < cols := fun l hl => by
    obtain ⟨e, he, h1, h2⟩ := hmem l hl
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp (hperm.mem_iff.mp he)
    rw [List.mem_range] at hk
    exact ⟨h1 ▸ hi k hk, h2 ▸ hj k hk⟩
  have hrowle : M.Pairwise fun a b => a.1 ≤ b.1 :=
    hlt.imp fun h => by unfold aux_lt at h; omega
  -- the state after the fold, and the running sum of its counts
  have hinit : ((Array.replicate (rows + 1) 0, #[], #[], none) :
      Array ℕ × Array ℕ × Array 𝕋 × Option (ℕ × ℕ)) = aux_state rows [] := by
    refine Prod.ext (Array.ext (by simp [aux_state, aux_counts]) fun k h1 h2 => ?_) rfl
    simp [aux_state, aux_counts]
  have hfold := aux_fold rows E []
  rw [← hinit, ← hMdef] at hfold
  have hA : step_compressFloat rows cols E =
      { rows, cols, columns := (M.map fun l => l.2.1).toArray,
        values := (M.map fun l => l.2.2).toArray,
        rowStart := aux_starts rows M } := by
    -- the running sum gives the row starts
    have hp := aux_prefix rows M rows le_rfl
    unfold step_compressFloat
    dsimp only
    rw [hfold]
    simp only [aux_state]
    rw [hp]
    congr 2
    refine List.map_congr_left fun n hn => ?_
    rw [List.mem_range] at hn
    exact if_pos (by omega)
  refine ⟨M, hlt, hbound, fun r c => ?_, fun hn => ?_, by rw [hA], by rw [hA], by rw [hA],
    by rw [hA], by rw [hA], fun r hr => ?_⟩
  · refine le_trans (le_of_eq ?_) (hsum r c)
    exact ((hperm.symm.filter _).map _).sum_eq
  -- without repeats the merge keeps the sorted list
  · have : (E.map fun e => (e.1, e.2.1)).Nodup := by
      refine (hperm.map _).nodup_iff.mpr ?_
      rwa [List.map_map]
    rw [hnd this]
    exact hperm
  -- row `r` sits between the rows below it and those above
  · have hsplit := aux_split M hrowle (r + 1)
    rw [aux_below M hrowle r] at hsplit
    set P := M.filter fun l => decide (l.1 < r) with hP
    set F := M.filter fun l => decide (l.1 = r) with hF
    set Q := M.filter fun l => !decide (l.1 < r + 1)
    have hstart : ∀ n, n < rows + 1 → (aux_starts rows M).getD n 0 =
        M.countP fun l => decide (l.1 < n) := fun n hn => by simp [aux_starts, Array.getD, hn]
    have h0 : M.countP (fun l => decide (l.1 < r)) = P.length := List.countP_eq_length_filter
    have h1 : M.countP (fun l => decide (l.1 < r + 1)) = P.length + F.length := by
      rw [List.countP_eq_length_filter, aux_below M hrowle r, List.length_append]
    -- the range of row `r` is the block of its entries
    unfold aux_row step_rangeFloat
    rw [hA]
    dsimp only
    rw [hstart r (by omega), hstart (r + 1) (by omega), h0, h1, Nat.add_sub_cancel_left,
      List.map_map]
    rcases hF' : F with _ | ⟨d, F'⟩
    · simp
    rw [← hF']
    refine Eq.trans (List.map_congr_left fun k hk => ?_) (aux_segment P F Q d _)
    -- position `k` of the block
    have hk' : k < F.length := List.mem_range.mp hk
    have hlen : P.length + k < (P ++ F ++ Q).length := by simp; omega
    have eM : M[P.length + k]?.getD d = (P ++ F ++ Q)[P.length + k]?.getD d := by rw [← hsplit]
    have hkM : P.length + k < M.length := by rw [hsplit]; exact hlen
    simp only [Function.comp, ← eM, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
      List.getElem?_map, Nat.add_comm k, List.getElem?_eq_getElem hkM, Option.map_some,
      Option.getD_some]


/-- One step of the merge of `step_rowBoundFloat`: the state is diagonal, sum and the two ends. -/
private def aux_step (M T : SparseMatrixData 𝕋) (i a0 b0 : ℕ) (s : 𝕋 × 𝕋 × ℕ × ℕ) :
    𝕋 × 𝕋 × ℕ × ℕ :=
  let (diagonal, sum, a, b) := s
  if a ≤ a0 ∧ b ≤ b0 then (diagonal, sum, a, b) else
  let ja : Option Nat := if a > a0 then some (M.columns.getD (a - 1) 0) else none
  let jb : Option Nat := if b > b0 then some (T.columns.getD (b - 1) 0) else none
  let j := max (ja.getD 0) (jb.getD 0)
  let useA := ja == some j
  let useB := jb == some j
  let mij := if useA then M.values.getD (a - 1) zero else zero
  let mji := if useB then T.values.getD (b - 1) zero else zero
  let a' := if useA then a - 1 else a
  let b' := if useB then b - 1 else b
  if j == i then (mij, sum, a', b')
  else (diagonal, addUp (addUp (step_absoluteFloat mij) (step_absoluteFloat mji)) sum, a', b')

/-- The sum of the entries of a row in column `i`. -/
private def aux_diag [SoundFloatArithmetic 𝕋] (i : ℕ) (P : List (ℕ × 𝕋)) : ℝ :=
  ((P.filter fun p => decide (p.1 = i)).map fun p => toReal p.2).sum

/-- The sum of the absolute entries of a row outside column `i`. -/
private def aux_off [SoundFloatArithmetic 𝕋] (i : ℕ) (P : List (ℕ × 𝕋)) : ℝ :=
  ((P.filter fun p => !decide (p.1 = i)).map fun p => |toReal p.2|).sum

/-- The absolute value taken is the absolute value. -/
private theorem aux_absolute [SoundFloatArithmetic 𝕋] (a : 𝕋) : -- --- CONCL ---
    toReal (step_absoluteFloat a) = |toReal a| := by -- --- PROOF ---
  unfold step_absoluteFloat
  split_ifs with h
  · have h1 := toReal_le_of_le h
    rw [toReal_neg] at h1 ⊢
    rw [abs_of_nonpos (by linarith)]
  · rw [toReal_maximum, toReal_neg]
    rfl

/-- What `step_rowBoundFloat` computes of one side: the last entry of the row not yet read, if it
is in column `j`, leaves it for the entries read. -/
private theorem aux_side (cols : Array ℕ) (vals : Array 𝕋) (a0 j : ℕ) (Pr : List (ℕ × 𝕋))
    (hget : ∀ t (ht : t < Pr.length), Pr[t] = (cols.getD (a0 + t) 0, vals.getD (a0 + t) zero))
    (hlt : Pr.Pairwise fun p q => p.1 < q.1) (hj : ∀ p ∈ Pr, p.1 ≤ j) : -- --- CONCL ---
    let a := a0 + Pr.length
    let ja : Option ℕ := if a > a0 then some (cols.getD (a - 1) 0) else none
    ∃ Pr' c, Pr = Pr' ++ c ∧ (∀ p ∈ c, p.1 = j) ∧ (∀ p ∈ Pr', p.1 < j) ∧
      (if ja == some j then a - 1 else a) = a0 + Pr'.length ∧
      ((ja == some j) = false → c = []) ∧
      ((ja == some j) = true → c = [(j, if ja == some j then vals.getD (a - 1) zero else zero)])
      := by -- --- PROOF ---
  intro a ja
  rcases List.eq_nil_or_concat Pr with rfl | ⟨N, p, rfl⟩
  · have : ja = none := by simp [ja, a]
    exact ⟨[], [], rfl, by simp, by simp, by simp [this, a], fun _ => rfl, by simp [this]⟩
  rw [List.concat_eq_append] at *
  have ha : a - 1 = a0 + N.length := by simp [a]
  have hp := hget N.length (by simp)
  rw [List.getElem_append_right le_rfl] at hp
  simp only [Nat.sub_self, List.getElem_cons_zero, ← ha] at hp
  have hja : ja = some p.1 := by
    have : a > a0 := by simp [a]
    simp [ja, this, hp]
  rw [List.pairwise_append] at hlt
  -- the last entry is in column `j`, or left of it
  by_cases h : p.1 = j
  · refine ⟨N, [p], rfl, by simpa using h, fun q hq => ?_, ?_, ?_, fun _ => ?_⟩
    · exact h ▸ hlt.2.2 q hq p (List.mem_singleton_self p)
    · simp [hja, h, ha]
    · simp [hja, h]
    · simp only [hja, h, beq_self_eq_true, if_true]
      rw [← h, hp]
  -- not read: it stays
  · have hpj : p.1 < j := lt_of_le_of_ne (hj p (by simp)) h
    have hne : (ja == some j) = false := by simp [hja, h]
    refine ⟨N ++ [p], [], by simp, by simp, fun q hq => ?_, ?_, fun _ => rfl, by simp [hne]⟩
    · rcases List.mem_append.mp hq with hq | hq
      · exact lt_trans (hlt.2.2 q hq p (List.mem_singleton_self p)) hpj
      · rwa [List.mem_singleton.mp hq]
    · simp [hne, a]

/-- The merge of the two rows: the diagonal is row `P`'s entry in column `i`, the sum bounds the
other absolute entries of both rows. -/
private theorem aux_merge_rows [SoundFloatArithmetic 𝕋] (M T : SparseMatrixData 𝕋) (i a0 b0 : ℕ)
    (P Q : List (ℕ × 𝕋)) (hP : P.Pairwise fun p q => p.1 < q.1)
    (hQ : Q.Pairwise fun p q => p.1 < q.1)
    (hgP : ∀ t (ht : t < P.length), P[t] = (M.columns.getD (a0 + t) 0, M.values.getD (a0 + t) zero))
    (hgQ : ∀ t (ht : t < Q.length), Q[t] = (T.columns.getD (b0 + t) 0, T.values.getD (b0 + t) zero))
    (l : List ℕ) (Pr Ps Qr Qs : List (ℕ × 𝕋)) (d s : 𝕋) (hPs : P = Pr ++ Ps) (hQs : Q = Qr ++ Qs)
    (hlen : Pr.length + Qr.length ≤ l.length)
    (hsep : ∀ p, p ∈ Pr ∨ p ∈ Qr → ∀ q, q ∈ Ps ∨ q ∈ Qs → p.1 < q.1)
    (hd : toReal d = aux_diag i Ps) (hs : aux_off i Ps + aux_off i Qs ≤ toReal s) : -- --- CONCL ---
    let r := l.foldl (fun st _ => aux_step M T i a0 b0 st) (d, s, a0 + Pr.length, b0 + Qr.length)
    toReal r.1 = aux_diag i P ∧ aux_off i P + aux_off i Q ≤ toReal r.2.1 := by -- --- PROOF ---
  induction l generalizing Pr Ps Qr Qs d s with
  | nil =>
    obtain ⟨rfl, rfl⟩ : Pr = [] ∧ Qr = [] := by
      simp only [List.length_nil, Nat.le_zero, Nat.add_eq_zero_iff, List.length_eq_zero_iff] at hlen
      exact hlen
    simp only [List.nil_append] at hPs hQs
    subst hPs hQs
    exact ⟨hd, hs⟩
  | cons x l ih =>
    intro r
    by_cases hdone : Pr = [] ∧ Qr = []
    · obtain ⟨rfl, rfl⟩ := hdone
      have e : aux_step M T i a0 b0 (d, s, a0, b0) = (d, s, a0, b0) := by
        simp [aux_step]
      have := ih [] Ps [] Qs d s hPs hQs (by simp) hsep hd hs
      simpa only [r, List.foldl_cons, List.length_nil, Nat.add_zero, e] using this
    -- the largest column left
    set ja : Option ℕ := if a0 + Pr.length > a0 then
      some (M.columns.getD (a0 + Pr.length - 1) 0) else none with hja
    set jb : Option ℕ := if b0 + Qr.length > b0 then
      some (T.columns.getD (b0 + Qr.length - 1) 0) else none with hjb
    set j := max (ja.getD 0) (jb.getD 0) with hj
    have hPr : Pr.Pairwise fun p q => p.1 < q.1 := (List.pairwise_append.mp (hPs ▸ hP)).1
    have hQr : Qr.Pairwise fun p q => p.1 < q.1 := (List.pairwise_append.mp (hQs ▸ hQ)).1
    have hgPr : ∀ t (ht : t < Pr.length),
        Pr[t] = (M.columns.getD (a0 + t) 0, M.values.getD (a0 + t) zero) := fun t ht => by
      have := hgP t (by simp [hPs]; omega)
      simpa [hPs, List.getElem_append_left ht] using this
    have hgQr : ∀ t (ht : t < Qr.length),
        Qr[t] = (T.columns.getD (b0 + t) 0, T.values.getD (b0 + t) zero) := fun t ht => by
      have := hgQ t (by simp [hQs]; omega)
      simpa [hQs, List.getElem_append_left ht] using this
    -- the last column of a side bounds its columns, and `j` is one of them
    have hlast : ∀ (cols : Array ℕ) (vals : Array 𝕋) (c0 : ℕ) (L : List (ℕ × 𝕋)),
        (∀ t (ht : t < L.length), L[t] = (cols.getD (c0 + t) 0, vals.getD (c0 + t) zero)) →
        (L.Pairwise fun p q => p.1 < q.1) → L ≠ [] →
        ∃ p ∈ L, (if c0 + L.length > c0 then some (cols.getD (c0 + L.length - 1) 0) else none) =
          some p.1 ∧ ∀ q ∈ L, q.1 ≤ p.1 := by
      intro cols vals c0 L hg hl hne
      have hpos : 0 < L.length := List.length_pos_iff.mpr hne
      refine ⟨L[L.length - 1], List.getElem_mem _, ?_, fun q hq => ?_⟩
      · rw [if_pos (by omega), hg _ (by omega), Nat.add_sub_assoc hpos]
      · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hq
        rcases Nat.lt_or_ge t (L.length - 1) with h | h
        · exact le_of_lt (List.pairwise_iff_getElem.mp hl t _ ht (by omega) h)
        · obtain rfl : t = L.length - 1 := by omega
          exact le_rfl
    -- every column left is at most `j`
    have hjP : ∀ p ∈ Pr, p.1 ≤ j := fun p hp => by
      obtain ⟨q, -, e, h⟩ := hlast _ _ _ _ hgPr hPr (List.ne_nil_of_mem hp)
      have : ja = some q.1 := e
      rw [hj, this]
      exact le_trans (h p hp) (le_max_left _ _)
    have hjQ : ∀ p ∈ Qr, p.1 ≤ j := fun p hp => by
      obtain ⟨q, -, e, h⟩ := hlast _ _ _ _ hgQr hQr (List.ne_nil_of_mem hp)
      have : jb = some q.1 := e
      rw [hj, this]
      exact le_trans (h p hp) (le_max_right _ _)
    -- and `j` is one of them
    have hex : ∃ p, (p ∈ Pr ∨ p ∈ Qr) ∧ p.1 = j := by
      by_cases hA : Pr = []
      · have hB : Qr ≠ [] := fun h => hdone ⟨hA, h⟩
        obtain ⟨q, hq, e, -⟩ := hlast _ _ _ _ hgQr hQr hB
        have h1 : jb = some q.1 := e
        have h2 : ja = none := by rw [hja, hA]; simp
        exact ⟨q, Or.inr hq, by rw [hj, h1, h2]; simp⟩
      obtain ⟨q, hq, e, -⟩ := hlast _ _ _ _ hgPr hPr hA
      have h1 : ja = some q.1 := e
      by_cases hB : Qr = []
      · have h2 : jb = none := by rw [hjb, hB]; simp
        exact ⟨q, Or.inl hq, by rw [hj, h1, h2]; simp⟩
      obtain ⟨q', hq', e', -⟩ := hlast _ _ _ _ hgQr hQr hB
      have h2 : jb = some q'.1 := e'
      rcases le_total q'.1 q.1 with h | h
      · exact ⟨q, Or.inl hq, by rw [hj, h1, h2]; simp [h]⟩
      · exact ⟨q', Or.inr hq', by rw [hj, h1, h2]; simp [h]⟩
    -- each side gives up its entry in column `j`
    obtain ⟨Pr', cA, eA, hcA, hPr', haA, hA0, hA1⟩ :=
      aux_side M.columns M.values a0 j Pr hgPr hPr hjP
    obtain ⟨Qr', cB, eB, hcB, hQr', haB, hB0, hB1⟩ :=
      aux_side T.columns T.values b0 j Qr hgQr hQr hjQ
    simp only [← hja] at haA hA0 hA1
    simp only [← hjb] at haB hB0 hB1
    -- what is read now lies in column `j`, what stays below it
    have hsuf : ∀ q, q ∈ Ps ∨ q ∈ Qs → j < q.1 := fun q hq => by
      obtain ⟨p, hp, h⟩ := hex
      exact h ▸ hsep p hp q hq
    have hsep' : ∀ p, p ∈ Pr' ∨ p ∈ Qr' → ∀ q, q ∈ cA ++ Ps ∨ q ∈ cB ++ Qs → p.1 < q.1 := by
      intro p hp q hq
      have hpj : p.1 < j := hp.elim (hPr' p) (hQr' p)
      rcases hq with hq | hq <;> rcases List.mem_append.mp hq with hq | hq
      · rwa [hcA q hq]
      · exact lt_trans hpj (hsuf q (Or.inl hq))
      · rwa [hcB q hq]
      · exact lt_trans hpj (hsuf q (Or.inr hq))
    -- at least one side shrinks
    have hshrink : Pr'.length + Qr'.length ≤ l.length := by
      have hne : cA ≠ [] ∨ cB ≠ [] := by
        obtain ⟨p, hp, h⟩ := hex
        rcases hp with hp | hp
        · rw [eA] at hp
          rcases List.mem_append.mp hp with hp | hp
          · exact absurd h (ne_of_lt (hPr' p hp))
          · exact Or.inl (List.ne_nil_of_mem hp)
        · rw [eB] at hp
          rcases List.mem_append.mp hp with hp | hp
          · exact absurd h (ne_of_lt (hQr' p hp))
          · exact Or.inr (List.ne_nil_of_mem hp)
      have h1 := congrArg List.length eA
      have h2 := congrArg List.length eB
      simp only [List.length_append, List.length_cons] at h1 h2 hlen
      rcases hne with h | h <;> have := List.length_pos_iff.mpr h <;> omega
    -- the suffixes grow by what was read
    have hPs' : P = Pr' ++ (cA ++ Ps) := by rw [hPs, eA, List.append_assoc]
    have hQs' : Q = Qr' ++ (cB ++ Qs) := by rw [hQs, eB, List.append_assoc]
    have happD : ∀ (u v : List (ℕ × 𝕋)), aux_diag i (u ++ v) = aux_diag i u + aux_diag i v :=
      fun u v => by simp [aux_diag, List.filter_append]
    have happO : ∀ (u v : List (ℕ × 𝕋)), aux_off i (u ++ v) = aux_off i u + aux_off i v :=
      fun u v => by simp [aux_off, List.filter_append]
    -- the value read on a side, `zero` where its row has no entry in column `j`
    have hval : ∀ (u : Bool) (c : List (ℕ × 𝕋)) (w : 𝕋), (∀ p ∈ c, p.1 = j) →
        (u = false → c = []) → (u = true → c = [(j, if u then w else zero)]) →
        aux_diag j c = toReal (if u then w else zero) ∧
          (∀ k, j = k → aux_off k c = 0) ∧
          ∀ k, j ≠ k → aux_diag k c = 0 ∧ aux_off k c = |toReal (if u then w else zero)| := by
      intro u c w _ h0 h1
      cases u
      · rw [h0 rfl]
        simp [aux_diag, aux_off, toReal_zero]
      · rw [h1 rfl]
        refine ⟨by simp [aux_diag], fun k hk => by simp [aux_off, hk], fun k hk => ?_⟩
        simp [aux_diag, aux_off, hk]
    have vA := hval (ja == some j) cA (M.values.getD (a0 + Pr.length - 1) zero) hcA hA0 hA1
    have vB := hval (jb == some j) cB (T.values.getD (b0 + Qr.length - 1) zero) hcB hB0 hB1
    have hmove : ¬(a0 + Pr.length ≤ a0 ∧ b0 + Qr.length ≤ b0) := fun h =>
      hdone ⟨List.length_eq_zero_iff.mp (by omega), List.length_eq_zero_iff.mp (by omega)⟩
    -- the step, on the diagonal or beside it
    set mij := if ja == some j then M.values.getD (a0 + Pr.length - 1) zero else zero with hmij
    set mji := if jb == some j then T.values.getD (b0 + Qr.length - 1) zero else zero with hmji
    have e : aux_step M T i a0 b0 (d, s, a0 + Pr.length, b0 + Qr.length) =
        if j == i then (mij, s, a0 + Pr'.length, b0 + Qr'.length)
        else (d, addUp (addUp (step_absoluteFloat mij) (step_absoluteFloat mji)) s,
          a0 + Pr'.length, b0 + Qr'.length) := by
      rw [← haA, ← haB]
      unfold aux_step
      simp only [if_neg hmove, ← hja, ← hjb, ← hj, ← hmij, ← hmji]
    simp only [r, List.foldl_cons, e]
    -- the diagonal column, or one beside it
    by_cases hji : j = i
    · rw [if_pos (by simpa using hji)]
      have h0 : aux_diag i Ps = 0 := by
        have : Ps.filter (fun p => decide (p.1 = i)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro q hq
          have := hsuf q (Or.inl hq)
          simp only [decide_eq_true_eq]
          omega
        simp [aux_diag, this]
      refine ih Pr' (cA ++ Ps) Qr' (cB ++ Qs) mij s hPs' hQs' hshrink hsep' ?_ ?_
      · rw [happD, h0, add_zero, ← hji]
        exact vA.1.symm
      · rw [happO, happO, vA.2.1 i hji, vB.2.1 i hji, zero_add, zero_add]
        exact hs
    -- beside the diagonal the two absolute values are added
    rw [if_neg (by simpa using hji)]
    refine ih Pr' (cA ++ Ps) Qr' (cB ++ Qs) d _ hPs' hQs' hshrink hsep' ?_ ?_
    · rw [happD, (vA.2.2 i hji).1, zero_add, hd]
    · have h1 := add_le_addUp (addUp (step_absoluteFloat mij) (step_absoluteFloat mji)) s
      have h2 := add_le_addUp (step_absoluteFloat mij) (step_absoluteFloat mji)
      rw [aux_absolute, aux_absolute] at h2
      rw [happO, happO, (vA.2.2 i hji).2, (vB.2.2 i hji).2]
      linarith

/-- The bound of a row covers its diagonal entry and half the other absolute entries of its row and
of its column. -/
private theorem aux_row_bound [SoundFloatArithmetic 𝕋] (M T : SparseMatrixData 𝕋) (i : ℕ)
    (hM : M.rowStart.getD i 0 ≤ M.rowStart.getD (i + 1) 0)
    (hT : T.rowStart.getD i 0 ≤ T.rowStart.getD (i + 1) 0)
    (hP : (aux_row M i).Pairwise fun p q => p.1 < q.1)
    (hQ : (aux_row T i).Pairwise fun p q => p.1 < q.1) : -- --- CONCL ---
    aux_diag i (aux_row M i) + (aux_off i (aux_row M i) + aux_off i (aux_row T i)) / 2 ≤
      toReal (step_rowBoundFloat M T i) := by -- --- PROOF ---
  have hget : ∀ (A : SparseMatrixData 𝕋) t (ht : t < (aux_row A i).length), (aux_row A i)[t] =
      (A.columns.getD (A.rowStart.getD i 0 + t) 0,
        A.values.getD (A.rowStart.getD i 0 + t) zero) := by
    intro A t ht
    simp [aux_row, step_rangeFloat, Nat.add_comm]
  have hlen : ∀ A : SparseMatrixData 𝕋,
      (aux_row A i).length = A.rowStart.getD (i + 1) 0 - A.rowStart.getD i 0 := fun A => by
    simp [aux_row, step_rangeFloat]
  -- the merge starts at both row ends
  set a0 := M.rowStart.getD i 0 with ha0
  set b0 := T.rowStart.getD i 0 with hb0
  have hlenP : (aux_row M i).length = M.rowStart.getD (i + 1) 0 - a0 := hlen M
  have hlenQ : (aux_row T i).length = T.rowStart.getD (i + 1) 0 - b0 := hlen T
  have h := aux_merge_rows M T i a0 b0 (aux_row M i) (aux_row T i) hP hQ (hget M) (hget T)
    (List.range ((M.rowStart.getD (i + 1) 0 - a0) + (T.rowStart.getD (i + 1) 0 - b0)))
    (aux_row M i) [] (aux_row T i) [] zero zero (by simp) (by simp)
    (by rw [List.length_range, hlenP, hlenQ]) (by simp)
    (by simp [aux_diag, toReal_zero]) (by simp [aux_off, toReal_zero])
  have ea : a0 + (aux_row M i).length = M.rowStart.getD (i + 1) 0 := by omega
  have eb : b0 + (aux_row T i).length = T.rowStart.getD (i + 1) 0 := by omega
  rw [ea, eb] at h
  -- its result, halved and added to the diagonal
  set r := (List.range ((M.rowStart.getD (i + 1) 0 - a0) + (T.rowStart.getD (i + 1) 0 - b0))).foldl
    (fun st _ => aux_step M T i a0 b0 st)
    (zero, zero, M.rowStart.getD (i + 1) 0, T.rowStart.getD (i + 1) 0) with hr
  have e : step_rowBoundFloat M T i = addUp r.1 (half r.2.1) := by
    rw [hr]
    rfl
  have h1 := add_le_addUp r.1 (half r.2.1)
  rw [toReal_half] at h1
  rw [e, ← h.1]
  linarith [h.2]

/-- The larger of two bounds is above both. -/
private theorem aux_larger [SoundFloatArithmetic 𝕋] (row bound : 𝕋) : -- --- CONCL ---
    toReal row ≤ toReal (step_largerFloat row bound) ∧
      toReal bound ≤ toReal (step_largerFloat row bound) := by -- --- PROOF ---
  unfold step_largerFloat
  split_ifs with h1 h2
  · exact ⟨toReal_le_of_le h1, le_rfl⟩
  · exact ⟨le_rfl, le_of_lt (toReal_lt_of_ltStrict h2)⟩
  have h3 := add_le_addUp (maximum row bound)
    (addUp (addUp row (neg row)) (addUp bound (neg bound)))
  have h4 := add_le_addUp (addUp row (neg row)) (addUp bound (neg bound))
  have h5 := add_le_addUp row (neg row)
  have h6 := add_le_addUp bound (neg bound)
  rw [toReal_neg] at h5 h6
  rw [toReal_maximum] at h3
  have h7 := le_max_left (toReal row) (toReal bound)
  have h8 := le_max_right (toReal row) (toReal bound)
  constructor <;> linarith

/-- The maximum over the rows, from the last, is above the bound of every row. -/
private theorem aux_max [SoundFloatArithmetic 𝕋] (g : ℕ → 𝕋) (n : ℕ) : -- --- CONCL ---
    ∀ r < n, toReal (g r) ≤ toReal ((List.range n).foldl (fun (bound : 𝕋) k =>
      if k == 0 then g (n - 1 - k) else step_largerFloat (g (n - 1 - k)) bound)
        zero) := by -- --- PROOF ---
  set f := fun (bound : 𝕋) (k : ℕ) =>
    if k == 0 then g (n - 1 - k) else step_largerFloat (g (n - 1 - k)) bound with hf
  have h : ∀ m, ∀ k < m, toReal (g (n - 1 - k)) ≤ toReal ((List.range m).foldl f zero) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro k hk
      -- one more row taken into the maximum
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set b := (List.range m).foldl f zero with hb
      by_cases hm : m = 0
      · subst hm
        obtain rfl : k = 0 := by omega
        simp [hf]
      have e : f b m = step_largerFloat (g (n - 1 - m)) b := by simp [hf, hm]
      rw [e]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · exact le_trans (ih k hk) (aux_larger _ _).2
      · exact (aux_larger _ _).1
  intro r hr
  have := h n (n - 1 - r) (by omega)
  rwa [show n - 1 - (n - 1 - r) = r by omega] at this

/-- A sum over a concatenation of lists is the sum over the lists of their sums. -/
private theorem aux_sum_flatMap {α β : Type} (L : List β) (f : β → List α) (g : α → ℝ) :
    ((L.flatMap f).map g).sum = (L.map fun b => ((f b).map g).sum).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [ih]

omit [FloatOps 𝕋] in
/-- A sum over a list sorted by row, row by row. -/
private theorem aux_by_row (M : List (ℕ × ℕ × 𝕋)) (hM : M.Pairwise fun a b => a.1 ≤ b.1) (n : ℕ)
    (hn : ∀ l ∈ M, l.1 < n) (g : ℕ × ℕ × 𝕋 → ℝ) :
    (M.map g).sum =
      ((List.range n).map fun r => ((M.filter fun l => decide (l.1 = r)).map g).sum).sum := by
  conv_lhs => rw [← aux_rows M hM n hn]
  exact aux_sum_flatMap _ _ _

omit [FloatOps 𝕋] in
/-- The entries of a row of sorted entries have increasing columns. -/
private theorem aux_columns (M : List (ℕ × ℕ × 𝕋)) (hM : M.Pairwise aux_lt)
    (r : ℕ) : -- --- CONCL ---
    ((M.filter fun l => decide (l.1 = r)).map fun l => (l.2.1, l.2.2)).Pairwise
      fun p q => p.1 < q.1 := by -- --- PROOF ---
  rw [List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ (hM.filter _)
  intro a b ha hb h
  have h1 := (List.mem_filter.mp ha).2
  have h2 := (List.mem_filter.mp hb).2
  simp only [decide_eq_true_eq] at h1 h2
  unfold aux_lt at h
  omega

/-- The entry `(r, c)` read from a row is the sum at its coordinates. -/
private theorem aux_read [SoundFloatArithmetic 𝕋] (M : List (ℕ × ℕ × 𝕋)) (r c : ℕ) :
    aux_diag c ((M.filter fun l => decide (l.1 = r)).map fun l => (l.2.1, l.2.2)) =
      aux_sum r c M := by
  unfold aux_diag aux_sum
  rw [List.filter_map, List.filter_filter, List.map_map]
  refine congrArg List.sum (congrArg _ (List.filter_congr fun l _ => ?_))
  simp [Bool.and_comm]

/-- The first match of a row without a repeated column is the sum over its column. -/
private theorem aux_find [SoundFloatArithmetic 𝕋] (P : List (ℕ × 𝕋))
    (hP : P.Pairwise fun p q => p.1 < q.1) (c : ℕ) : -- --- CONCL ---
    toReal (((P.find? fun p => p.1 == c).map Prod.snd).getD zero) = aux_diag c
        P := by -- --- PROOF ---
  induction P with
  | nil => simp [aux_diag, toReal_zero]
  | cons p P ih =>
    rw [List.pairwise_cons] at hP
    by_cases h : p.1 = c
    · have : P.filter (fun p => decide (p.1 = c)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro q hq
        have := hP.1 q hq
        simp only [decide_eq_true_eq]
        omega
      simp [aux_diag, h, this]
    · have e : aux_diag c (p :: P) = aux_diag c P := by simp [aux_diag, h]
      rw [e, ← ih hP.2, List.find?_cons_of_neg (by simpa using h)]

/-- A fold of upward additions from `z` bounds the sum of the terms' lower bounds. -/
private theorem aux_foldUp [SoundFloatArithmetic 𝕋] (l : List ℕ) (f : ℕ → 𝕋) (g : ℕ → ℝ)
    (h : ∀ k, g k ≤ toReal (f k)) (z : 𝕋) : -- --- CONCL ---
    toReal z + (l.map g).sum ≤ toReal (l.foldl (fun s k => addUp s (f k)) z) := by -- --- PROOF ---
  induction l generalizing z with
  | nil => simp
  | cons k l ih =>
    have h1 := add_le_addUp z (f k)
    have h2 := h k
    have h3 := ih (addUp z (f k))
    simp only [List.map_cons, List.sum_cons, List.foldl_cons]
    linarith

/-- The same with the term as the first argument. -/
private theorem aux_foldUp' [SoundFloatArithmetic 𝕋] (l : List ℕ) (f : ℕ → 𝕋) (g : ℕ → ℝ)
    (h : ∀ k, g k ≤ toReal (f k)) (z : 𝕋) : -- --- CONCL ---
    toReal z + (l.map g).sum ≤ toReal (l.foldl (fun s k => addUp (f k) s) z) := by -- --- PROOF ---
  induction l generalizing z with
  | nil => simp
  | cons k l ih =>
    have h1 := add_le_addUp (f k) z
    have h2 := h k
    have h3 := ih (addUp (f k) z)
    simp only [List.map_cons, List.sum_cons, List.foldl_cons]
    linarith

/-- Entry `r` of a table over the rows. -/
private theorem aux_table (n r : ℕ) (hr : r < n) (f : ℕ → 𝕋) :
    ((List.range n).toArray.map f).getD r zero = f r := by
  simp [Array.getD, hr]

omit [FloatOps 𝕋] in
/-- The entries of the rows of the compressed coordinates, in order. -/
private theorem aux_augment (L : ℕ → List (ℕ × 𝕋)) (n : ℕ) (r : ℕ) (hr : r < n)
    (d : ℕ × 𝕋) : -- --- CONCL ---
    (List.range (L r).length).map (fun k =>
      ((List.range n).flatMap L)[((List.range r).flatMap L).length + k]?.getD d) = L
        r := by -- --- PROOF ---
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hr
  have e : (List.range (r + m + 1)).flatMap L = (List.range r).flatMap L ++ L r ++
      ((List.range m).map (r + 1 + ·)).flatMap L := by
    rw [show r + m + 1 = (r + 1) + m by omega, List.range_add, List.flatMap_append,
      List.range_succ, List.flatMap_append]
    simp
  rw [e]
  refine (aux_segment _ _ _ d id).trans (List.map_id _)


-- =====================================  MAIN DEFINITION  ====================================== --

end SparseMatrixFloat

open SparseMatrixFloat

/-- `SparseMatrix(rows, cols, i, j, v)`: the compressed rows of the coordinates. -/
def sparseMatrixFloat (rows cols : Nat) (i j : Array Nat) (v : Array 𝕋) : SparseMatrixData 𝕋 :=
  -- 1. the entries by row, then column; equal coordinates keep their order
  let sorted := step_sortedFloat i j v
  -- 2. equal coordinates are summed
  step_compressFloat rows cols sorted

/-- `SparseMatrix::matvec`: row by row the sum of its entries times `x`, from the first. -/
def SparseMatrixData.matvecFloat (A : SparseMatrixData 𝕋) (x : Array 𝕋) : Array 𝕋 :=
  (List.range A.rows).toArray.map fun r =>
    (step_rangeFloat A r).foldl (fun s k =>
      addUp s (mulUp (A.values.getD k zero) (x.getD (A.columns.getD k 0) zero))) zero

/-- `SparseMatrix::matvec_down`: the same summed from the last entry. -/
def SparseMatrixData.matvecDownFloat (A : SparseMatrixData 𝕋) (x : Array 𝕋) : Array 𝕋 :=
  (List.range A.rows).toArray.map fun r =>
    (step_rangeFloat A r).reverse.foldl (fun s k =>
      addUp (mulUp (A.values.getD k zero) (x.getD (A.columns.getD k 0) zero)) s) zero

/-- `SparseMatrix::host_dense`: the dense matrix row by row, zero where nothing is stored. -/
def SparseMatrixData.denseFloat (A : SparseMatrixData 𝕋) : Array 𝕋 :=
  (List.range (A.rows * A.cols)).toArray.map fun p =>
    ((step_rangeFloat A (p / A.cols)).find? fun k => A.columns.getD k 0 == p % A.cols).elim zero
      fun k => A.values.getD k zero

/-- `SparseMatrix::transpose`: each entry `(r, c)` becomes `(c, r)`. -/
def SparseMatrixData.transposeFloat (A : SparseMatrixData 𝕋) : SparseMatrixData 𝕋 :=
  let entries := (List.range A.rows).flatMap fun r =>
    (step_rangeFloat A r).map fun k => (A.columns.getD k 0, r)
  sparseMatrixFloat A.cols A.rows (entries.map (·.1)).toArray (entries.map (·.2)).toArray A.values

/-- `SparseMatrix::augment_column`: each row keeps its entries and gets the entry of `u` after them
(a zero is not stored). -/
def SparseMatrixData.augmentColumnFloat (A : SparseMatrixData 𝕋) (u : Array 𝕋) :
    SparseMatrixData 𝕋 :=
  let (rowStart, columns, values) := (List.range A.rows).foldl
    (fun (rowStart, columns, values) r =>
      let (columns, values) := (step_rangeFloat A r).foldl
        (fun (cs, vs) k => (cs.push (A.columns.getD k 0), vs.push (A.values.getD k zero)))
        (columns, values)
      let x := u.getD r zero
      let (columns, values) :=
        if le x zero && le zero x then (columns, values) else (columns.push A.rows, values.push x)
      (rowStart.push values.size, columns, values)) (#[0], #[], #[])
  { rows := A.rows + 1, cols := A.rows + 1, rowStart := rowStart.push values.size, columns, values }

/-- `SparseMatrix::quad_bound_up`: the bound of the quadratic form, the maximum over the rows from
the last, seeded at the last row. -/
def SparseMatrixData.quadBoundUpFloat (A : SparseMatrixData 𝕋) : 𝕋 :=
  -- 1. the transpose, to merge the rows of M and of M'
  let T := A.transposeFloat
  -- 2. row by row, from the last
  let bound := (List.range A.rows).foldl (fun (bound : 𝕋) k =>
    let row := step_rowBoundFloat A T (A.rows - 1 - k)
    if k == 0 then row else step_largerFloat row bound) zero
  -- 3. the empty matrix has bound 0
  if A.rows == 0 then zero else bound


/-! ## What the sparse operations guarantee -/

/-- The stored entries of row `r`: column and value, in order. -/
def SparseMatrixData.row (A : SparseMatrixData 𝕋) (r : ℕ) : List (ℕ × 𝕋) :=
  (step_rangeFloat A r).map fun k => (A.columns.getD k 0, A.values.getD k zero)

variable [SoundFloatArithmetic 𝕋]

/-- The entry `(r, c)` of the stored matrix: the sum of the values stored at `c` in row `r`. -/
def SparseMatrixData.entry (A : SparseMatrixData 𝕋) (r c : ℕ) : ℝ :=
  (((A.row r).filter fun p => decide (p.1 = c)).map fun p => toReal p.2).sum

/-- The stored entries are the sums of the coordinates given, rounded up, and exactly those values
where no coordinate repeats. -/
theorem sparseMatrixFloat_entry (rows cols : ℕ) (i j : Array ℕ) (v : Array 𝕋)
    (hi : ∀ k < i.size, i.getD k 0 < rows) (hj : ∀ k < i.size, j.getD k 0 < cols) (r c : ℕ)
    (hr : r < rows) : -- --- CONCL ---
    -- the values given at `(r, c)`, summed exactly
    let given : ℝ := (((List.range i.size).filter
      fun k => decide (i.getD k 0 = r ∧ j.getD k 0 = c)).map fun k => toReal (v.getD k zero)).sum
    given ≤ (sparseMatrixFloat rows cols i j v).entry r c ∧
      (((List.range i.size).map fun k => (i.getD k 0, j.getD k 0)).Nodup →
        (sparseMatrixFloat rows cols i j v).entry r c = given) := by -- --- PROOF ---
  intro given
  obtain ⟨M, -, -, hsum, hperm, -, -, -, -, -, hrow⟩ := aux_canon rows cols i j v hi hj _ rfl
  have he : (sparseMatrixFloat rows cols i j v).entry r c = aux_sum r c M := by
    rw [← aux_read]
    exact congrArg (aux_diag c) (hrow r hr)
  have hin : given = aux_sum r c ((List.range i.size).map fun k =>
      (i.getD k 0, j.getD k 0, v.getD k zero)) := by
    unfold given aux_sum
    rw [List.filter_map, List.map_map]
    rfl
  rw [he, hin]
  exact ⟨hsum r c, fun h => (((hperm h).filter _).map _).sum_eq⟩

/-- `matvec` bounds the product of the stored matrix with `x` from above. -/
theorem SparseMatrixData.matvecFloat_le (A : SparseMatrixData 𝕋) (x : Array 𝕋) (r : ℕ)
    (hr : r < A.rows) : -- --- CONCL ---
    ((A.row r).map fun p => toReal p.2 * toReal (x.getD p.1 zero)).sum ≤
      toReal ((A.matvecFloat x).getD r zero) := by -- --- PROOF ---
  have h := aux_foldUp (step_rangeFloat A r)
    (fun k => mulUp (A.values.getD k zero) (x.getD (A.columns.getD k 0) zero))
    (fun k => toReal (A.values.getD k zero) * toReal (x.getD (A.columns.getD k 0) zero))
    (fun k => mul_le_mulUp _ _) zero
  rw [toReal_zero, zero_add] at h
  rw [matvecFloat, aux_table _ _ hr, SparseMatrixData.row, List.map_map]
  exact h

/-- `matvecDown`, the sum from the last entry, bounds the same product from above. -/
theorem SparseMatrixData.matvecDownFloat_le (A : SparseMatrixData 𝕋) (x : Array 𝕋) (r : ℕ)
    (hr : r < A.rows) : -- --- CONCL ---
    ((A.row r).map fun p => toReal p.2 * toReal (x.getD p.1 zero)).sum ≤
      toReal ((A.matvecDownFloat x).getD r zero) := by -- --- PROOF ---
  have h := aux_foldUp' (step_rangeFloat A r).reverse
    (fun k => mulUp (A.values.getD k zero) (x.getD (A.columns.getD k 0) zero))
    (fun k => toReal (A.values.getD k zero) * toReal (x.getD (A.columns.getD k 0) zero))
    (fun k => mul_le_mulUp _ _) zero
  rw [toReal_zero, zero_add, List.map_reverse, List.sum_reverse] at h
  rw [matvecDownFloat, aux_table _ _ hr, SparseMatrixData.row, List.map_map]
  exact h

/-- The dense matrix has the stored entries. -/
theorem sparseMatrixFloat_denseFloat (rows cols : ℕ) (i j : Array ℕ) (v : Array 𝕋)
    (hi : ∀ k < i.size, i.getD k 0 < rows) (hj : ∀ k < i.size, j.getD k 0 < cols) (r c : ℕ)
    (hr : r < rows) (hc : c < cols) : -- --- CONCL ---
    toReal ((sparseMatrixFloat rows cols i j v).denseFloat.getD (r * cols + c) zero) =
      (sparseMatrixFloat rows cols i j v).entry r c := by -- --- PROOF ---
  obtain ⟨M, hlt, -, -, -, hrows, hcols, -, -, -, hrow⟩ := aux_canon rows cols i j v hi hj _ rfl
  set A := sparseMatrixFloat rows cols i j v with hA
  have hr' : A.rows = rows := hrows
  have hc' : A.cols = cols := hcols
  have hk : r * cols + c < rows * cols := by
    calc r * cols + c < (r + 1) * cols := by rw [Nat.add_mul, one_mul]; omega
      _ ≤ rows * cols := Nat.mul_le_mul_right _ hr
  have hdiv : (r * cols + c) / cols = r := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hc, Nat.zero_add]
  have hmod : (r * cols + c) % cols = c := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
  -- entry `(r, c)` of the dense matrix is the first one of column `c` in row `r`
  have e : A.denseFloat.getD (r * cols + c) zero =
      (((A.row r).find? fun p => p.1 == c).map Prod.snd).getD zero := by
    rw [SparseMatrixData.denseFloat, hr', hc', aux_table _ _ hk, hdiv, hmod,
      SparseMatrixData.row, List.find?_map]
    have helim : ∀ o : Option ℕ, o.elim zero (fun k => A.values.getD k zero) =
        (o.map fun k => A.values.getD k zero).getD zero := fun o => by cases o <;> rfl
    refine (helim _).trans ?_
    rw [Option.map_map]
    rfl
  have hrowr : A.row r = (M.filter fun l => decide (l.1 = r)).map fun l => (l.2.1, l.2.2) :=
    hrow r hr
  rw [e, aux_find _ (hrowr ▸ aux_columns M hlt r)]
  rfl

/-- The rows of the transpose: the entries `(c, r)` of the canonical form of the matrix. -/
private theorem aux_transpose (rows cols : ℕ) (i j : Array ℕ) (v : Array 𝕋)
    (hi : ∀ k < i.size, i.getD k 0 < rows) (hj : ∀ k < i.size, j.getD k 0 < cols) : -- --- CONCL ---
    ∃ M N : List (ℕ × ℕ × 𝕋), M.Pairwise aux_lt ∧ (∀ l ∈ M, l.1 < rows ∧ l.2.1 < cols) ∧
      (∀ r < rows, (sparseMatrixFloat rows cols i j v).row r =
        (M.filter fun l => decide (l.1 = r)).map fun l => (l.2.1, l.2.2)) ∧
      N.Pairwise aux_lt ∧ N.Perm (M.map fun l => (l.2.1, l.1, l.2.2)) ∧
      (∀ c < cols, (sparseMatrixFloat rows cols i j v).transposeFloat.row c =
        (N.filter fun l => decide (l.1 = c)).map fun l => (l.2.1, l.2.2)) ∧
      (sparseMatrixFloat rows cols i j v).rowStart =
        ((List.range (rows + 1)).map fun n => M.countP fun l => decide (l.1 < n)).toArray ∧
      (sparseMatrixFloat rows cols i j v).transposeFloat.rowStart =
        ((List.range (cols + 1)).map fun n => N.countP fun l => decide (l.1 <
        n)).toArray := by -- --- PROOF ---
  obtain ⟨M, hlt, hbound, -, -, hrows, hcols, -, hvals, hstart, hrow⟩ :=
    aux_canon rows cols i j v hi hj _ rfl
  set A := sparseMatrixFloat rows cols i j v with hA
  have hrowle : M.Pairwise fun a b => a.1 ≤ b.1 :=
    hlt.imp fun h => by unfold aux_lt at h; omega
  -- the coordinates of the transpose are those of `M`, swapped
  have hent : ((List.range A.rows).flatMap fun r =>
      (step_rangeFloat A r).map fun k => (A.columns.getD k 0, r)) =
      M.map fun l => (l.2.1, l.1) := by
    conv_rhs => rw [← aux_rows M hrowle rows fun l hl => (hbound l hl).1]
    rw [show A.rows = rows from hrows, List.map_flatMap]
    refine List.flatMap_congr fun r hr => ?_
    rw [List.mem_range] at hr
    have h := congrArg (List.map fun p : ℕ × 𝕋 => (p.1, r)) (hrow r hr)
    simp only [aux_row, List.map_map] at h
    refine h.trans (List.map_congr_left fun l hl => ?_)
    have := (List.mem_filter.mp hl).2
    simp only [decide_eq_true_eq] at this
    simp [this]
  -- the transposed coordinates
  set iT : Array ℕ := (M.map fun l => l.2.1).toArray with hiT
  set jT : Array ℕ := (M.map fun l => l.1).toArray with hjT
  set vT : Array 𝕋 := (M.map fun l => l.2.2).toArray with hvT
  have hT : A.transposeFloat = sparseMatrixFloat cols rows iT jT vT := by
    unfold SparseMatrixData.transposeFloat
    dsimp only
    rw [hent, show A.cols = cols from hcols, show A.rows = rows from hrows,
      show A.values = vT from hvals, List.map_map, List.map_map]
    rfl
  -- they are the swapped entries of `M`
  have hswap : (List.range iT.size).map (fun k => (iT.getD k 0, jT.getD k 0, vT.getD k zero)) =
      M.map fun l => (l.2.1, l.1, l.2.2) := by
    refine List.ext_getElem (by simp [hiT]) fun k h1 h2 => ?_
    have hk : k < M.length := by simpa [hiT] using h1
    simp [iT, jT, vT, Array.getD, hk]
  have hget : ∀ k < iT.size, iT.getD k 0 < cols ∧ jT.getD k 0 < rows := fun k hk => by
    have hk' : k < M.length := by simpa [hiT] using hk
    have := hbound M[k] (List.getElem_mem hk')
    simp [iT, jT, Array.getD, hk', this.1, this.2]
  obtain ⟨N, hltN, -, -, hpermN, -, -, -, -, hstartN, hrowN⟩ :=
    aux_canon cols rows iT jT vT (fun k hk => (hget k hk).1) (fun k hk => (hget k hk).2) _ rfl
  -- no coordinate repeats among them
  have hnd : ((List.range iT.size).map fun k => (iT.getD k 0, jT.getD k 0)).Nodup := by
    have e : (List.range iT.size).map (fun k => (iT.getD k 0, jT.getD k 0)) =
        M.map fun l => (l.2.1, l.1) := by
      have := congrArg (List.map fun t : ℕ × ℕ × 𝕋 => (t.1, t.2.1)) hswap
      simpa only [List.map_map, Function.comp_def] using this
    rw [e, List.Nodup, List.pairwise_map]
    refine hlt.imp fun {a b} h hab => ?_
    have h1 := (Prod.mk.inj hab).1
    have h2 := (Prod.mk.inj hab).2
    unfold aux_lt at h
    omega
  have hNle : N.Pairwise fun a b => a.1 ≤ b.1 := hltN.imp fun h => by unfold aux_lt at h; omega
  refine ⟨M, N, hlt, hbound, hrow, hltN, (hpermN hnd).trans
    (by unfold aux_inputs; rw [hswap]), fun c hc => ?_,
    hstart, ?_⟩
  · rw [hT]
    exact hrowN c hc
  -- the row starts of the transpose count the entries of the earlier rows
  rw [hT]
  exact hstartN


/-- The transpose has the entries of the matrix, swapped. -/
theorem sparseMatrixFloat_transposeFloat (rows cols : ℕ) (i j : Array ℕ) (v : Array 𝕋)
    (hi : ∀ k < i.size, i.getD k 0 < rows) (hj : ∀ k < i.size, j.getD k 0 < cols) (r c : ℕ)
    (hr : r < rows) (hc : c < cols) : -- --- CONCL ---
    (sparseMatrixFloat rows cols i j v).transposeFloat.entry c r =
      (sparseMatrixFloat rows cols i j v).entry r c := by -- --- PROOF ---
  obtain ⟨M, N, -, -, hrow, -, hperm, hrowT, -, -⟩ := aux_transpose rows cols i j v hi hj
  have h1 : (sparseMatrixFloat rows cols i j v).transposeFloat.entry c r = aux_sum c r N := by
    rw [← aux_read]
    exact congrArg (aux_diag r) (hrowT c hc)
  have h2 : (sparseMatrixFloat rows cols i j v).entry r c = aux_sum r c M := by
    rw [← aux_read]
    exact congrArg (aux_diag c) (hrow r hr)
  rw [h1, h2]
  unfold aux_sum
  rw [((hperm.filter _).map _).sum_eq, List.filter_map, List.map_map]
  refine congrArg List.sum (congrArg _ (List.filter_congr fun l _ => ?_))
  simp [Bool.and_comm]

/-- The entry `u_r` as row `r` of the augmented matrix gets it: none if it is zero. -/
def SparseMatrixData.appended (A : SparseMatrixData 𝕋) (u : Array 𝕋) (r : ℕ) : List (ℕ × 𝕋) :=
  if le (u.getD r zero) zero && le zero (u.getD r zero) then [] else [(A.rows, u.getD r zero)]

omit [SoundFloatArithmetic 𝕋] in
/-- The column appended: every row keeps its entries and gets the entry of `u` after them unless it
is zero, and the new row is empty. -/
theorem SparseMatrixData.augmentColumnFloat_row (A : SparseMatrixData 𝕋)
    (u : Array 𝕋) : -- --- CONCL ---
    (∀ r < A.rows, (A.augmentColumnFloat u).row r = A.row r ++ A.appended u r) ∧
      (A.augmentColumnFloat u).row A.rows = [] := by -- --- PROOF ---
  set L : ℕ → List (ℕ × 𝕋) := fun r => A.row r ++ A.appended u r with hL
  set before : ℕ → ℕ := fun n => ((List.range n).flatMap L).length with hbefore
  -- the inner loop pushes the row's entries
  set push := fun (p : Array ℕ × Array 𝕋) (k : ℕ) =>
    (p.1.push (A.columns.getD k 0), p.2.push (A.values.getD k zero)) with hpushdef
  have hpush : ∀ (l : List ℕ) (cs : Array ℕ) (vs : Array 𝕋),
      l.foldl push (cs, vs) =
        (cs ++ (l.map fun k => A.columns.getD k 0).toArray,
          vs ++ (l.map fun k => A.values.getD k zero).toArray) := by
    intro l
    induction l with
    | nil => simp
    | cons k l ih =>
      intro cs vs
      simp only [List.foldl_cons, ih, List.map_cons, Prod.mk.injEq]
      constructor <;> exact Array.ext' (by simp [hpushdef])
  -- the state after `n` rows
  set step := fun (st : Array ℕ × Array ℕ × Array 𝕋) (r : ℕ) =>
    let p := (step_rangeFloat A r).foldl push (st.2.1, st.2.2)
    let x := u.getD r zero
    let q := if le x zero && le zero x then p else (p.1.push A.rows, p.2.push x)
    (st.1.push q.2.size, q.1, q.2) with hstep
  -- the columns and values of the first `n` rows
  set pair := fun (n : ℕ) => ((((List.range n).flatMap L).map Prod.fst).toArray,
    (((List.range n).flatMap L).map Prod.snd).toArray) with hpair
  have hstate : ∀ n, (List.range n).foldl step (#[0], #[], #[]) =
      (((List.range (n + 1)).map before).toArray,
        (((List.range n).flatMap L).map Prod.fst).toArray,
        (((List.range n).flatMap L).map Prod.snd).toArray) := by
    intro n
    induction n with
    | zero => simp [hbefore]
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      -- row `n` appends its entries and the one of `u`
      have hq : (if le (u.getD n zero) zero && le zero (u.getD n zero) then
          (step_rangeFloat A n).foldl push
            (pair n)
          else (((step_rangeFloat A n).foldl push
            (pair n)).1.push A.rows,
            ((step_rangeFloat A n).foldl push
            (pair n)).2.push (u.getD n zero))) =
          pair (n + 1) := by
        have hs : (List.range (n + 1)).flatMap L = (List.range n).flatMap L ++ L n := by
          simp [List.range_succ]
        have hLn : L n = (step_rangeFloat A n).map
            (fun k => (A.columns.getD k 0, A.values.getD k zero)) ++ A.appended u n := rfl
        simp only [hpair]
        rw [hpush, hs, hLn]
        unfold SparseMatrixData.appended
        split_ifs <;> simp [Function.comp_def]
      -- the step pushes those and the new end of the row
      have e : ∀ a : Array ℕ, step (a, (pair n).1, (pair n).2) n =
          (a.push (pair (n + 1)).2.size, (pair (n + 1)).1, (pair (n + 1)).2) := fun a => by
        rw [← hq]
      refine (e _).trans (Prod.ext ?_ (by simp [hpair, List.range_succ]))
      have hsize : (pair (n + 1)).2.size = before (n + 1) := by simp [hpair, hbefore]
      rw [hsize, List.range_succ (n := n + 1), List.map_append]
      simp
  have hB : (A.augmentColumnFloat u).columns =
        (((List.range A.rows).flatMap L).map Prod.fst).toArray ∧
      (A.augmentColumnFloat u).values = (((List.range A.rows).flatMap L).map Prod.snd).toArray ∧
      (A.augmentColumnFloat u).rowStart =
        (((List.range (A.rows + 1)).map before) ++ [before A.rows]).toArray := by
    -- the matrix is that state with the empty last row
    have e : A.augmentColumnFloat u =
        (let st := (List.range A.rows).foldl step (#[0], #[], #[])
         { rows := A.rows + 1, cols := A.rows + 1, rowStart := st.1.push st.2.2.size,
           columns := st.2.1, values := st.2.2 }) := rfl
    rw [e, hstate]
    refine ⟨rfl, rfl, ?_⟩
    simp [hbefore]
  obtain ⟨hc, hv, hs⟩ := hB
  have hget : ∀ n ≤ A.rows, (A.augmentColumnFloat u).rowStart.getD n 0 = before n := fun n hn => by
    have h1 : n < A.rows + 1 := by omega
    rw [hs, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
      List.getElem?_append_left (by simpa using h1)]
    simp [h1]
  have hlast : (A.augmentColumnFloat u).rowStart.getD (A.rows + 1) 0 = before A.rows := by
    rw [hs, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
      List.getElem?_append_right (by simp)]
    simp
  -- row `r` is the block of `L r` after the earlier rows
  refine ⟨fun r hr => ?_, ?_⟩
  swap
  · simp [SparseMatrixData.row, step_rangeFloat, hget A.rows le_rfl, hlast]
  have hsucc : before (r + 1) = before r + (L r).length := by
    simp [hbefore, List.range_succ]
  -- the row read from the three arrays is `L r`
  change (A.augmentColumnFloat u).row r = L r
  unfold SparseMatrixData.row step_rangeFloat
  rw [hget r (le_of_lt hr), hget (r + 1) hr, hsucc, Nat.add_sub_cancel_left, List.map_map]
  refine Eq.trans (List.map_congr_left fun k hk => ?_) (aux_augment L A.rows r hr (0, zero))
  rw [List.mem_range] at hk
  simp only [Function.comp, hc, hv, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    List.getElem?_map, Nat.add_comm k, hbefore]
  have hlt : before r + k < ((List.range A.rows).flatMap L).length := by
    have h1 : before (r + 1) ≤ before A.rows := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hr)
      rw [hbefore]
      dsimp only
      rw [hm, List.range_add (n := r.succ), List.flatMap_append, List.length_append]
      exact Nat.le_add_right _ _
    have h2 : before r + k < before A.rows := by omega
    exact h2
  rw [hbefore] at hlt
  rw [List.getElem?_eq_getElem hlt]
  rfl

/-- The bound of the quadratic form of a square sparse matrix: `xᵀ A x ≤ quadBoundUp · ‖x‖²`. -/
theorem sparseMatrixFloat_quadBoundUpFloat (n : ℕ) (i j : Array ℕ) (v : Array 𝕋)
    (hi : ∀ k < i.size, i.getD k 0 < n) (hj : ∀ k < i.size, j.getD k 0 < n)
    (x : ℕ → ℝ) : -- --- CONCL ---
    ((List.range n).map fun r => (((sparseMatrixFloat n n i j v).row r).map fun p =>
        toReal p.2 * x r * x p.1).sum).sum ≤
      toReal (sparseMatrixFloat n n i j v).quadBoundUpFloat *
        ((List.range n).map fun r => x r ^ 2).sum := by -- --- PROOF ---
  obtain ⟨M, N, hlt, hbound, hrow, hltN, hperm, hrowT, hstart, hstartN⟩ :=
    aux_transpose n n i j v hi hj
  set A := sparseMatrixFloat n n i j v with hA
  have hrows : A.rows = n := by
    obtain ⟨-, -, -, -, -, h, -⟩ := aux_canon n n i j v hi hj _ rfl
    exact h
  have hsort : ∀ L : List (ℕ × ℕ × 𝕋), L.Pairwise aux_lt → L.Pairwise fun a b => a.1 ≤ b.1 :=
    fun L h => h.imp fun h => by unfold aux_lt at h; omega
  have hNn : ∀ l ∈ N, l.1 < n := fun l hl => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (hperm.mem_iff.mp hl)
    exact (hbound a ha).2
  -- row starts never decrease
  have hmono : ∀ (L : List (ℕ × ℕ × 𝕋)) (B : SparseMatrixData 𝕋), B.rowStart =
      ((List.range (n + 1)).map fun m => L.countP fun l => decide (l.1 < m)).toArray → ∀ r < n,
      B.rowStart.getD r 0 ≤ B.rowStart.getD (r + 1) 0 := by
    intro L B h r hr
    have h1 : r < n + 1 := by omega
    have e : ∀ m < n + 1, B.rowStart.getD m 0 = L.countP fun l => decide (l.1 < m) :=
      fun m hm => by rw [h]; simp [Array.getD, hm]
    rw [e r h1, e (r + 1) (by omega)]
    exact List.countP_mono_left fun a _ ha => by
      simp only [decide_eq_true_eq] at ha ⊢
      omega
  set q := toReal A.quadBoundUpFloat with hq
  -- the three parts of a row: diagonal, half its other entries, half those of its column
  set D : ℕ × ℕ × 𝕋 → ℝ := fun l => if l.2.1 = l.1 then toReal l.2.2 else |toReal l.2.2| / 2
  set O : ℕ × ℕ × 𝕋 → ℝ := fun l => if l.2.1 = l.1 then 0 else |toReal l.2.2| / 2
  have hsplitRow : ∀ (r : ℕ) (L : List (ℕ × ℕ × 𝕋)),
      (((L.filter fun l => decide (l.1 = r)).map D)).sum = aux_diag r
        ((L.filter fun l => decide (l.1 = r)).map fun l => (l.2.1, l.2.2)) + aux_off r
        ((L.filter fun l => decide (l.1 = r)).map fun l => (l.2.1, l.2.2)) / 2 ∧
      (((L.filter fun l => decide (l.1 = r)).map O)).sum = aux_off r
        ((L.filter fun l => decide (l.1 = r)).map fun l => (l.2.1, l.2.2)) / 2 := by
    -- the two sides of the bound as sums over a row
    intro r L
    have h : ∀ l ∈ L.filter fun l => decide (l.1 = r), l.1 = r := fun l hl => by
      simpa using (List.mem_filter.mp hl).2
    generalize L.filter (fun l => decide (l.1 = r)) = F at h ⊢
    induction F with
    | nil => simp [aux_diag, aux_off]
    | cons a F ih =>
      obtain ⟨h1, h2⟩ := ih fun l hl => h l (List.mem_cons_of_mem _ hl)
      have ha := h a List.mem_cons_self
      simp only [List.map_cons, List.sum_cons, h1, h2, D, O, ha, aux_diag, aux_off,
        List.filter_cons]
      by_cases hc : a.2.1 = r
      · simp [hc, add_assoc]
      · simp [hc]
        constructor <;> ring
  -- each row of the bound
  have hrowq : ∀ r < n, ((M.filter fun l => decide (l.1 = r)).map D).sum +
      ((N.filter fun l => decide (l.1 = r)).map O).sum ≤ q := by
    intro r hr
    have h1 := hrow r hr
    have h2 := hrowT r hr
    have h3 := aux_row_bound A A.transposeFloat r (hmono M A hstart r hr)
      (hmono N A.transposeFloat hstartN r hr) (by
        change (A.row r).Pairwise _
        rw [h1]
        exact aux_columns M hlt r) (by
        change (A.transposeFloat.row r).Pairwise _
        rw [h2]
        exact aux_columns N hltN r)
    change aux_diag r (A.row r) + (aux_off r (A.row r) + aux_off r (A.transposeFloat.row r)) / 2
      ≤ _ at h3
    -- the maximum over the rows covers row `r`
    rw [h1, h2] at h3
    have h4 := aux_max (fun r => step_rowBoundFloat A A.transposeFloat r) n r hr
    have h5 : A.quadBoundUpFloat = (List.range n).foldl (fun (bound : 𝕋) k =>
        if k == 0 then step_rowBoundFloat A A.transposeFloat (n - 1 - k)
        else step_largerFloat (step_rowBoundFloat A A.transposeFloat (n - 1 - k)) bound) zero := by
      unfold SparseMatrixData.quadBoundUpFloat
      dsimp only
      rw [hrows, if_neg (by simp; omega)]
    rw [← h5] at h4
    rw [(hsplitRow r M).1, (hsplitRow r N).2, hq]
    linarith
  have hMn : ∀ l ∈ M, l.1 < n := fun l hl => (hbound l hl).1
  -- the form over the entries, each off-diagonal one split between its two coordinates
  have hform : ((List.range n).map fun r => ((A.row r).map fun p =>
      toReal p.2 * x r * x p.1).sum).sum =
      (M.map fun l => toReal l.2.2 * x l.1 * x l.2.1).sum := by
    rw [aux_by_row M (hsort M hlt) n hMn]
    refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
    rw [hrow r (List.mem_range.mp hr), List.map_map]
    refine congrArg List.sum (List.map_congr_left fun l hl => ?_)
    have := (List.mem_filter.mp hl).2
    simp only [decide_eq_true_eq] at this
    simp [this]
  have hterm : (M.map fun l => toReal l.2.2 * x l.1 * x l.2.1).sum ≤
      (M.map fun l => D l * x l.1 ^ 2).sum + (M.map fun l => O l * x l.2.1 ^ 2).sum := by
    -- term by term: `2 |x_r x_c| ≤ x_r² + x_c²`
    rw [← List.sum_map_add]
    refine List.sum_le_sum fun l _ => ?_
    simp only [D, O]
    split_ifs with h
    · rw [h]
      exact le_of_eq (by ring)
    have h1 : toReal l.2.2 * x l.1 * x l.2.1 ≤ |toReal l.2.2| * (|x l.1| * |x l.2.1|) := by
      refine le_trans (le_abs_self _) (le_of_eq ?_)
      rw [abs_mul, abs_mul, mul_assoc]
    have h2 : |x l.1| * |x l.2.1| ≤ (x l.1 ^ 2 + x l.2.1 ^ 2) / 2 := by
      have := two_mul_le_add_sq |x l.1| |x l.2.1|
      rw [sq_abs, sq_abs] at this
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg (toReal l.2.2))
    linarith
  -- the second sum runs over the transpose
  have hswap : (M.map fun l => O l * x l.2.1 ^ 2).sum = (N.map fun l => O l * x l.1 ^ 2).sum := by
    rw [(hperm.map _).sum_eq, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun l _ => ?_)
    simp only [Function.comp, O, eq_comm]
  -- both sums row by row
  have hgroup : ∀ (L : List (ℕ × ℕ × 𝕋)), L.Pairwise aux_lt → (∀ l ∈ L, l.1 < n) →
      ∀ F : ℕ × ℕ × 𝕋 → ℝ, (L.map fun l => F l * x l.1 ^ 2).sum =
        ((List.range n).map fun r =>
          ((L.filter fun l => decide (l.1 = r)).map F).sum * x r ^ 2).sum := by
    intro L hL hLn F
    rw [aux_by_row L (hsort L hL) n hLn]
    refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
    rw [← List.sum_map_mul_right]
    refine congrArg List.sum (List.map_congr_left fun l hl => ?_)
    have := (List.mem_filter.mp hl).2
    simp only [decide_eq_true_eq] at this
    rw [this]
  rw [hform]
  refine le_trans hterm ?_
  rw [hswap, hgroup M hlt hMn D, hgroup N hltN hNn O, ← List.sum_map_add,
    ← List.sum_map_mul_left]
  refine List.sum_le_sum fun r hr => ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (hrowq r (List.mem_range.mp hr)) (sq_nonneg _)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
