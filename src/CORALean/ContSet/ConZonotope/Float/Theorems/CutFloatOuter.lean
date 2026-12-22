module

public import CORALean.ContSet.ConZonotope.Float.Operations.CutFloat
public import CORALean.Global.Float.SoundFloatArithmetic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# `cutFloat` keeps every point of the cut

A factor vector `ξ` in the unit box whose point `x = c + G ξ` satisfies the rows `A x ≤ b`,
`Ae x = be` of the polytope satisfies the rows `C ξ ≤ d` that `cutFloat` returns: the cut set is
enclosed. `d` is rounded up and carries the rounding of `C` against the factors.

## Inputs
* `c` – center
* `G` – generator rows
* `h` – number of factors
* `A` – inequality rows
* `b` – their offsets
* `Ae` – equality rows
* `be` – their offsets
* `ξ` – factors
* `x` – point

## Hypotheses
* `hA` – each inequality row has as many entries as the center
* `hAe` – each equality row has as many entries as the center
* `hb` – an offset per inequality row
* `hbe` – an offset per equality row
* `hξ` – factors in the unit box
* `hx` – the point of the factors
* `hle` – the point meets the inequalities
* `heq` – the point meets the equalities

## Conclusion
* each returned row holds at the factors
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic CutFloat

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- An entry of two arrays one after the other. -/
private theorem aux_getD_append {α : Type} (x y : Array α) (i : ℕ) (d : α) :
    (x ++ y).getD i d = if i < x.size then x.getD i d else y.getD (i - x.size) d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_append]
  split_ifs <;> rfl

/-- An entry of a mapped array, inside it. -/
private theorem aux_getD_map {α β : Type} (f : α → β) (x : Array α) (i : ℕ) (d : α) (d' : β)
    (hi : i < x.size) : (x.map f).getD i d' = f (x.getD i d) := by
  simp [Array.getD, hi]

/-- A fold of upward additions from `z` bounds the sum of the terms' lower bounds. -/
private theorem aux_foldUp (n : ℕ) (f : ℕ → 𝕋) (g : ℕ → ℝ) (z : 𝕋)
    (h : ∀ k < n, g k ≤ toReal (f k)) : -- --- CONCL ---
    toReal z + ∑ k ∈ Finset.range n, g k ≤
      toReal ((List.range n).foldl (fun s k => addUp s (f k)) z) := by -- --- PROOF ---
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := add_le_addUp ((List.range n).foldl (fun s k => addUp s (f k)) z) (f n)
    have h2 := h n n.lt_succ_self
    have h3 := ih fun k hk => h k (Nat.lt_succ_of_lt hk)
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Finset.sum_range_succ]
    linarith

/-- A dot product summed from the last term, rounded up, bounds the exact one. -/
private theorem aux_dotUp (a : Array 𝕋) (G : Array (Array 𝕋)) (j : ℕ) : -- --- CONCL ---
    ∑ l ∈ Finset.range a.size, toReal (a.getD l zero) * toReal ((G.getD l #[]).getD j zero) ≤
      toReal (step_dotFloat a G j) := by -- --- PROOF ---
  unfold step_dotFloat
  suffices ∀ (n : ℕ) (z : 𝕋), toReal z + ∑ l ∈ Finset.range n,
      toReal (a.getD l zero) * toReal ((G.getD l #[]).getD j zero) ≤
      toReal ((List.range n).reverse.foldl (fun acc l =>
        addUp (mulUp (a.getD l zero) ((G.getD l #[]).getD j zero)) acc) z) by
    simpa [toReal_zero] using this a.size zero
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro z
    have h1 := add_le_addUp (mulUp (a.getD n zero) ((G.getD n #[]).getD j zero)) z
    have h2 := mul_le_mulUp (a.getD n zero) ((G.getD n #[]).getD j zero)
    have h3 := ih (addUp (mulUp (a.getD n zero) ((G.getD n #[]).getD j zero)) z)
    simp only [List.range_succ, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.singleton_append, List.foldl_cons, Finset.sum_range_succ]
    linarith

/-- The same rounded down is below the exact one. -/
private theorem aux_dotDown (a : Array 𝕋) (G : Array (Array 𝕋)) (j : ℕ) : -- --- CONCL ---
    toReal (step_dotDownFloat a G j) ≤ ∑ l ∈ Finset.range a.size,
      toReal (a.getD l zero) * toReal ((G.getD l #[]).getD j zero) := by -- --- PROOF ---
  unfold step_dotDownFloat
  suffices ∀ (n : ℕ) (z : 𝕋), toReal ((List.range n).reverse.foldl (fun acc l =>
      addDown (mulDown (a.getD l zero) ((G.getD l #[]).getD j zero)) acc) z) ≤
      toReal z + ∑ l ∈ Finset.range n,
        toReal (a.getD l zero) * toReal ((G.getD l #[]).getD j zero) by
    simpa [toReal_zero] using this a.size zero
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro z
    have h1 := addDown_le_add (mulDown (a.getD n zero) ((G.getD n #[]).getD j zero)) z
    have h2 := mulDown_le_mul (a.getD n zero) ((G.getD n #[]).getD j zero)
    have h3 := ih (addDown (mulDown (a.getD n zero) ((G.getD n #[]).getD j zero)) z)
    simp only [List.range_succ, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.singleton_append, List.foldl_cons, Finset.sum_range_succ]
    linarith

/-- One row: the point's inequality carries over to the returned row. -/
private theorem aux_row (a c : Array 𝕋) (G : Array (Array 𝕋)) (h : ℕ) (r : 𝕋) (ξ : ℕ → ℝ)
    (ha : a.size = c.size) (hξ : ∀ j < h, |ξ j| ≤ 1)
    (hr : ∑ l ∈ Finset.range c.size, toReal (a.getD l zero) * (toReal (c.getD l zero) +
      ∑ j ∈ Finset.range h, toReal ((G.getD l #[]).getD j zero) * ξ j)
        ≤ toReal r) : -- --- CONCL ---
    ∑ j ∈ Finset.range h, toReal (step_dotFloat a G j) * ξ j ≤
      toReal (addUp (addUp (addUp r (neg (step_dotDownFloat a (c.map fun x => #[x]) 0)))
        (step_slackFloat a G h)) zero) := by -- --- PROOF ---
  set low : 𝕋 := step_dotDownFloat a (c.map fun x => #[x]) 0 with hlow
  set A : ℕ → ℝ := fun j => ∑ l ∈ Finset.range a.size,
    toReal (a.getD l zero) * toReal ((G.getD l #[]).getD j zero) with hAdef
  set K : ℝ := ∑ l ∈ Finset.range a.size, toReal (a.getD l zero) * toReal (c.getD l zero) with hKdef
  -- the point: the center's part and the factors' part
  have hsplit : K + ∑ j ∈ Finset.range h, A j * ξ j ≤ toReal r := by
    refine le_trans (le_of_eq ?_) hr
    simp only [hAdef, hKdef, ← ha, Finset.sum_mul]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_add, Finset.mul_sum]
    simp only [mul_assoc]
  have hK : toReal low ≤ K := by
    refine le_trans (aux_dotDown a _ 0) (le_of_eq ?_)
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' : l < c.size := ha ▸ Finset.mem_range.mp hl
    simp [Array.getD, hl']
  -- the slack bounds the gap between `C` rounded up and the exact product
  have hslack : ∑ j ∈ Finset.range h, (toReal (step_dotFloat a G j) - A j) ≤
      toReal (step_slackFloat a G h) := by
    have := aux_foldUp h
      (fun j => addUp (step_dotFloat a G j) (neg (step_dotDownFloat a G j)))
      (fun j => toReal (step_dotFloat a G j) - A j) zero fun j _ => by
        have h1 := add_le_addUp (step_dotFloat a G j) (neg (step_dotDownFloat a G j))
        have h2 := aux_dotDown a G j
        rw [toReal_neg] at h1
        simp only [hAdef]
        linarith
    simpa [step_slackFloat, toReal_zero] using this
  have hgap : ∑ j ∈ Finset.range h, toReal (step_dotFloat a G j) * ξ j ≤
      ∑ j ∈ Finset.range h, A j * ξ j +
        ∑ j ∈ Finset.range h, (toReal (step_dotFloat a G j) - A j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    have h1 : A j ≤ toReal (step_dotFloat a G j) := aux_dotUp a G j
    have h2 := abs_le.mp (hξ j (Finset.mem_range.mp hj))
    nlinarith
  -- the three upward additions of the offset
  have h1 := add_le_addUp r (neg low)
  have h2 := add_le_addUp (addUp r (neg low)) (step_slackFloat a G h)
  have h3 := add_le_addUp (addUp (addUp r (neg low)) (step_slackFloat a G h)) zero
  rw [toReal_neg] at h1
  rw [toReal_zero] at h3
  linarith


-- =======================================  MAIN THEOREM  ======================================= --

theorem cutFloat_outer (c : Array 𝕋) (G : Array (Array 𝕋)) (h : ℕ) (A : Array (Array 𝕋))
    (b : Array 𝕋) (Ae : Array (Array 𝕋)) (be : Array 𝕋) (ξ x : ℕ → ℝ)
    (hA : ∀ a ∈ A, a.size = c.size) (hAe : ∀ a ∈ Ae, a.size = c.size) (hb : b.size = A.size)
    (hbe : be.size = Ae.size) (hξ : ∀ j < h, |ξ j| ≤ 1)
    (hx : ∀ l < c.size, x l = toReal (c.getD l zero) +
      ∑ j ∈ Finset.range h, toReal ((G.getD l #[]).getD j zero) * ξ j)
    (hle : ∀ i < A.size, ∑ l ∈ Finset.range c.size,
      toReal ((A.getD i #[]).getD l zero) * x l ≤ toReal (b.getD i zero))
    (heq : ∀ i < Ae.size, ∑ l ∈ Finset.range c.size,
      toReal ((Ae.getD i #[]).getD l zero) * x l = toReal (be.getD i zero)) : -- --- CONCL ---
    ∀ i < (cutFloat c G h A b Ae be).2.size,
      ∑ j ∈ Finset.range h,
        toReal (((cutFloat c G h A b Ae be).1.getD i #[]).getD j zero) * ξ j ≤
        toReal ((cutFloat c G h A b Ae be).2.getD i zero) := by -- --- PROOF ---
  intro i hi
  set a := (step_rowsFloat A b Ae be).1 with ha
  set r := (step_rowsFloat A b Ae be).2 with hr
  have hra : r.size = a.size := by
    simp [a, r, step_rowsFloat, hb, hbe]
  have hir : i < r.size := by simpa [cutFloat, r] using hi
  have hia : i < a.size := hra ▸ hir
  -- row `i` of the rows: it has the center's length and holds at the point
  have key : (a.getD i #[]).size = c.size ∧ ∑ l ∈ Finset.range c.size,
      toReal ((a.getD i #[]).getD l zero) * x l ≤ toReal (r.getD i zero) := by
    have hadd : ∀ x : 𝕋, toReal x ≤ toReal (addUp x zero) := fun x => by
      simpa [toReal_zero] using add_le_addUp x zero
    have hsize : i < A.size + Ae.size + Ae.size := by
      simpa [a, step_rowsFloat, Nat.add_assoc] using hia
    -- the three blocks of the rows: inequalities, equalities, their negations
    have earows : a = A ++ Ae ++ Ae.map (·.map neg) := rfl
    have erhs : r = b.map (addUp · zero) ++ be.map (addUp · zero) ++
        be.map (fun x => addUp (neg x) zero) := rfl
    have hmem : ∀ (X : Array (Array 𝕋)) (k : ℕ), k < X.size → X.getD k #[] ∈ X := fun X k hk => by
      simp [Array.getD, hk]
    rcases lt_or_ge i A.size with h1 | h1
    · have e1 : a.getD i #[] = A.getD i #[] := by
        rw [earows, aux_getD_append, if_pos (by simp; omega), aux_getD_append, if_pos h1]
      have e2 : r.getD i zero = addUp (b.getD i zero) zero := by
        rw [erhs, aux_getD_append, if_pos (by simp; omega), aux_getD_append,
          if_pos (by simp; omega), aux_getD_map _ b i zero zero (by omega)]
      rw [e1, e2]
      exact ⟨hA _ (hmem A i h1), le_trans (hle i h1) (hadd _)⟩
    rcases lt_or_ge i (A.size + Ae.size) with h2 | h2
    · -- an equality as `a x ≤ b`
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
      have hk : k < Ae.size := by omega
      have e1 : a.getD (A.size + k) #[] = Ae.getD k #[] := by
        rw [earows, aux_getD_append, if_pos (by simp; omega), aux_getD_append, if_neg (by omega),
          Nat.add_sub_cancel_left]
      have e2 : r.getD (A.size + k) zero = addUp (be.getD k zero) zero := by
        rw [erhs, aux_getD_append, if_pos (by simp; omega), aux_getD_append,
          if_neg (by simp; omega), Array.size_map, hb, Nat.add_sub_cancel_left,
          aux_getD_map _ be k zero zero (by omega)]
      rw [e1, e2]
      exact ⟨hAe _ (hmem Ae k hk), le_trans (le_of_eq (heq k hk)) (hadd _)⟩
    · -- an equality as `-a x ≤ -b`
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h2
      have hk : k < Ae.size := by omega
      have e1 : a.getD (A.size + Ae.size + k) #[] = (Ae.getD k #[]).map neg := by
        rw [earows, aux_getD_append, if_neg (by simp), Array.size_append, Nat.add_sub_cancel_left,
          aux_getD_map _ Ae k #[] #[] hk]
      have e2 : r.getD (A.size + Ae.size + k) zero = addUp (neg (be.getD k zero)) zero := by
        rw [erhs, aux_getD_append, if_neg (by simp; omega), Array.size_append, Array.size_map,
          Array.size_map, hb, hbe, Nat.add_sub_cancel_left,
          aux_getD_map _ be k zero zero (by omega)]
      rw [e1, e2]
      refine ⟨by simpa using hAe _ (hmem Ae k hk), le_trans (le_of_eq ?_) (hadd _)⟩
      -- the negated row's entries
      have hneg : ∀ l, toReal (((Ae.getD k #[]).map neg).getD l zero) =
          -toReal ((Ae.getD k #[]).getD l zero) := fun l => by
        by_cases hl : l < (Ae.getD k #[]).size
        · rw [aux_getD_map neg _ l zero zero hl, toReal_neg]
        · have h0 : ∀ x : Array 𝕋, x.size ≤ l → x.getD l zero = zero := fun x hx => by
            simp [Array.getD, Nat.not_lt.mpr hx]
          rw [h0 _ (by simpa using not_lt.mp hl), h0 _ (not_lt.mp hl), toReal_zero, neg_zero]
      rw [toReal_neg, ← heq k hk]
      simp only [hneg, neg_mul]
      rw [Finset.sum_neg_distrib]
  -- the returned row is that row mapped onto the factors
  have row := aux_row (a.getD i #[]) c G h (r.getD i zero) ξ key.1 hξ
    (le_trans (le_of_eq (Finset.sum_congr rfl fun l hl => by
      rw [hx l (Finset.mem_range.mp hl)])) key.2)
  have e1 : (cutFloat c G h A b Ae be).1.getD i #[] =
      (List.range h).toArray.map (step_dotFloat (a.getD i #[]) G) := by
    simp [cutFloat, ← ha, Array.getD, hia]
  have e2 : (cutFloat c G h A b Ae be).2.getD i zero =
      addUp (addUp (addUp (r.getD i zero)
        (neg (step_dotDownFloat (a.getD i #[]) (c.map fun x => #[x]) 0)))
        (step_slackFloat (a.getD i #[]) G h)) zero := by
    simp only [cutFloat, ← ha, ← hr]
    simp [Array.getD, hir]
  rw [e1, e2]
  refine le_trans (le_of_eq ?_) row
  refine Finset.sum_congr rfl fun j hj => ?_
  simp [Array.getD, Finset.mem_range.mp hj]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
