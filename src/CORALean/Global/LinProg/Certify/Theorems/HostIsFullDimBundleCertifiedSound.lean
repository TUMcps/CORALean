module

public import CORALean.Global.LinProg.Certify.Operations.HostIsFullDimCertified
public import CORALean.Global.LinProg.Certify.Theorems.InteriorCertifiedSound
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A bundle that CORA.cpp finds full-dimensional is

The one constrained zonotope of the bundle lies in every member: the factors of a member are a block
of its factors, and its rows make the member's point that of the first one. So an interior point of
it is one of the intersection.

## Inputs
* `tol` – the thickness that is refused
* `n` – their dimension
* `Zs` – the members, zonotopes without constraints
* `Z` – their intersection as the solver sees it

## Hypotheses
* `h` – the answer is `true`

## Conclusion
* the intersection of the members, read exactly, has an interior point
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- Zero is read as zero. -/
private theorem HostConZonotope.aux_zero : ToRat.toRat (zero : 𝕋) = 0 := by
  have := ToRat.toReal_toRat (zero : 𝕋)
  rw [toReal_zero] at this
  exact_mod_cast this

/-- An entry of rows read exactly. -/
private theorem HostConZonotope.aux_entry (G : Array (Array 𝕋)) (i j : ℕ) : -- --- CONCL ---
    ((ExactConZonotope.entry (G.map (·.map ToRat.toRat)) i j : ℚ) : ℝ) =
      toReal ((G.getD i #[]).getD j zero) := by -- --- PROOF ---
  rw [← ToRat.toReal_toRat, ExactConZonotope.entry]
  congr 1
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases G[i]? with
  | none => simp [HostConZonotope.aux_zero]
  | some row => cases h : row[j]? <;> simp [h, HostConZonotope.aux_zero]

/-- A sum over all factors with the weights of one block is one over the block. -/
private theorem HostConZonotope.aux_block {m a l : ℕ} (hl : a + l ≤ m) (g : ℕ → ℚ) (s : ℚ)
    (x : Fin m → ℝ) : -- --- CONCL ---
    ∑ j : Fin m, (((if a ≤ (j : ℕ) ∧ (j : ℕ) < a + l then s * g (j - a) else 0 : ℚ)) : ℝ) * x j =
      s * ∑ j : Fin l, (g j : ℝ) * x ⟨a + j, by omega⟩ := by -- --- PROOF ---
  -- over the naturals, `x` read as `0` beyond its end
  set X : ℕ → ℝ := fun j => if h : j < m then x ⟨j, h⟩ else 0 with hX
  have h1 : ∑ j : Fin m, (((if a ≤ (j : ℕ) ∧ (j : ℕ) < a + l then s * g (j - a) else 0 : ℚ)) : ℝ)
      * x j = ∑ j ∈ Finset.range m,
        (((if a ≤ j ∧ j < a + l then s * g (j - a) else 0 : ℚ)) : ℝ) * X j := by
    rw [Finset.sum_range]
    exact Finset.sum_congr rfl fun j _ => by simp [hX]
  have h2 : ∑ j : Fin l, (g j : ℝ) * x ⟨a + j, by omega⟩ =
      ∑ j ∈ Finset.range l, (g j : ℝ) * X (a + j) := by
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : a + (j : ℕ) < m := by omega
    simp [hX, this]
  rw [h1, h2, Finset.mul_sum]
  -- only the block contributes
  rw [← Finset.sum_subset (s₁ := Finset.Ico a (a + l)) (by
    intro j hj; simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega) (by
    intro j _ hj
    rw [if_neg (by simpa only [Finset.mem_Ico] using hj)]
    simp)]
  rw [Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr (by simp) fun j hj => ?_
  have hj : j < l := by simpa using hj
  rw [if_pos ⟨by omega, by omega⟩]
  push_cast
  simp only [Nat.add_sub_cancel_left]
  ring

/-- An entry of the sum of two rows given by functions. -/
private theorem HostConZonotope.aux_zip {m j : ℕ} (hj : j < m) (f g : ℕ → ℚ) :
    (Array.zipWith (· + ·) ((List.range m).toArray.map f) ((List.range m).toArray.map g)).getD j 0
      = f j + g j := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_zipWith, Array.getElem?_map,
    List.getElem?_toArray, List.getElem?_range hj, Option.map_some, Option.getD_some]

/-- A point of the one constrained zonotope is one of every member. -/
private theorem HostConZonotope.aux_member (n : ℕ) (Zs : Array (HostConZonotope 𝕋)) {k : ℕ}
    (hk : k < Zs.size) {q : Fin n → ℝ} (hq : q ∈ (exactBundle n Zs).toSet) : -- --- CONCL ---
    ∃ x : Fin Zs[k].m → ℝ, (∀ j, |x j| ≤ 1) ∧ ∀ i : Fin n, q i =
      toReal (Zs[k].c.getD i zero) +
        ∑ j : Fin Zs[k].m, toReal ((Zs[k].G.getD i #[]).getD j zero) * x j := by -- --- PROOF ---
  obtain ⟨x, ⟨hbox, hrows⟩, rfl⟩ := hq
  -- the members, the blocks of their factors and the rows, as in the definition
  set member := fun k => (Zs.getD k ⟨n, 0, #[], #[], #[], #[]⟩).exact with hmember
  set first := fun k => ((List.range k).map fun l => (member l).m).sum with hfirst
  have hsucc : ∀ l, first (l + 1) = first l + (member l).m := fun l => by
    simp [hfirst, List.range_succ]
  have hmono : ∀ a b, a ≤ b → first a ≤ first b := fun a b hab => by
    induction hab with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (by rw [hsucc]; omega)
  have hget : ∀ l (hl : l < Zs.size), member l = Zs[l].exact := fun l hl => by
    simp [hmember, Array.getD, hl]
  -- every block of factors ends before the last
  have hend : ∀ l, l < Zs.size → first l + (member l).m ≤ first Zs.size := fun l hl => by
    rw [← hsucc]; exact hmono _ _ hl
  -- what the block of member `l` adds to coordinate `i`
  set part : (l : ℕ) → l < Zs.size → ℕ → ℝ := fun l hl i =>
    ∑ j : Fin (member l).m, (ExactConZonotope.entry (member l).G i j : ℝ) *
      x ⟨first l + j, lt_of_lt_of_le (by omega) (hend l hl)⟩ with hpart
  have hrow : ∀ l (hl : l < Zs.size) (i : ℕ) (s : ℚ), ∑ j : Fin (first Zs.size),
      (((if first l ≤ (j : ℕ) ∧ (j : ℕ) < first (l + 1) then
        s * ExactConZonotope.entry (member l).G i (j - first l) else 0 : ℚ)) : ℝ) * x j =
      s * part l hl i := fun l hl i s => by
    rw [hsucc]
    exact HostConZonotope.aux_block (hend l hl)
      (fun j => ExactConZonotope.entry (member l).G i j) s x
  have h0 : 0 < Zs.size := by omega
  -- the point is the first member's
  have hpoint : ∀ i : Fin n, (exactBundle n Zs).point x i =
      ((member 0).c.getD i 0 : ℚ) + part 0 h0 i := fun i => by
    have := hrow 0 h0 i 1
    rw [Rat.cast_one, one_mul] at this
    rw [← this]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => congrArg (· * x j) ?_)
    have hi : (i : ℕ) < n := i.isLt
    have hj : (j : ℕ) < first Zs.size := j.isLt
    simp [exactBundle, ExactConZonotope.entry, Array.getD, hi, hmember, hfirst]
  -- and that of every other one
  have hall : ∀ i : Fin n, (exactBundle n Zs).point x i =
      ((member k).c.getD i 0 : ℚ) + part k hk i := fun i => by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact hpoint i
    rw [hpoint i]
    set pairs := (List.range (Zs.size - 1)).flatMap fun k => (List.range n).map fun i => (k + 1, i)
      with hpairs
    have hmem : (k, (i : ℕ)) ∈ pairs := by
      simp only [hpairs, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
      exact ⟨k - 1, by omega, i, i.isLt, by omega, rfl⟩
    obtain ⟨r, hr, hri⟩ := List.getElem_of_mem hmem
    have hrow' := hrows r (by simpa [exactBundle, hpairs] using hr)
    -- the row of the constraints that ties member `k` to the first in coordinate `i`
    have hpr : pairs[r]? = some (k, (i : ℕ)) := by rw [List.getElem?_eq_getElem hr, hri]
    have hb : (exactBundle n Zs).b.getD r 0 =
        (member k).c.getD i 0 - (member 0).c.getD i 0 := by
      show ((pairs.map fun p => (member p.1).c.getD p.2 0 -
        (member 0).c.getD p.2 0).toArray).getD r 0 = _
      rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map, hpr]
      rfl
    have hA : ∀ j : Fin (first Zs.size), ExactConZonotope.entry (exactBundle n Zs).A r j =
        (if first 0 ≤ (j : ℕ) ∧ (j : ℕ) < first (0 + 1) then
          1 * ExactConZonotope.entry (member 0).G i (j - first 0) else 0) +
        (if first k ≤ (j : ℕ) ∧ (j : ℕ) < first (k + 1) then
          -1 * ExactConZonotope.entry (member k).G i (j - first k) else 0) := fun j => by
      -- the row of the pair `(k, i)`, by the definition
      set row := fun (k i : ℕ) (s : ℚ) => (List.range (first Zs.size)).toArray.map fun j =>
        if first k ≤ j ∧ j < first (k + 1) then
          s * ExactConZonotope.entry (member k).G i (j - first k) else 0 with hrowdef
      have : (exactBundle n Zs).A.getD r #[] =
          Array.zipWith (· + ·) (row 0 i 1) (row k i (-1)) := by
        show ((pairs.map fun p => Array.zipWith (· + ·) (row 0 p.2 1)
          (row p.1 p.2 (-1))).toArray).getD r #[] = _
        rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map, hpr]
        rfl
      rw [ExactConZonotope.entry, this]
      exact HostConZonotope.aux_zip j.isLt _ _
    rw [hb] at hrow'
    -- the row says that both parts differ by the difference of the centers
    have hsum : ∑ j : Fin (first Zs.size),
        (ExactConZonotope.entry (exactBundle n Zs).A r j : ℝ) * x j =
        part 0 h0 i - part k hk i := by
      simp only [hA, Rat.cast_add, add_mul, Finset.sum_add_distrib]
      rw [hrow 0 h0 i 1, hrow k hk i (-1)]
      push_cast
      ring
    have := hsum.symm.trans hrow'
    push_cast at this
    linarith
  -- the member's own factors
  have hm : (member k).m = Zs[k].m := by rw [hget k hk]; rfl
  refine ⟨fun j => x ⟨first k + j, lt_of_lt_of_le (by omega) (hend k hk)⟩, fun j => hbox _,
    fun i => ?_⟩
  rw [hall i]
  have hc : (((member k).c.getD i 0 : ℚ) : ℝ) = toReal (Zs[k].c.getD i zero) := by
    rw [← ToRat.toReal_toRat, hget k hk]
    congr 1
    simp only [exact, Array.getD_eq_getD_getElem?, Array.getElem?_map]
    cases Zs[k].c[(i : ℕ)]? <;> simp [HostConZonotope.aux_zero]
  rw [hc]
  refine congrArg _ ?_
  rw [hpart]
  -- the same sum over the same number of factors
  refine Fintype.sum_equiv (finCongr hm) _ _ fun j => ?_
  have := HostConZonotope.aux_entry Zs[k].G i j
  simp only [hget k hk, exact, finCongr_apply, Fin.val_cast]
  rw [this]


-- =======================================  MAIN THEOREM  ======================================= --

theorem HostConZonotope.isFullDimBundleCertified_sound {tol : 𝕋} {n : ℕ}
    {Zs : Array (HostConZonotope 𝕋)} {Z : HostConZonotope 𝕋}
    (h : isFullDimCertified tol (exactBundle n Zs) Z = true) : -- --- CONCL ---
    (interior {q : Fin n → ℝ | ∀ (k : ℕ) (hk : k < Zs.size),
      ∃ x : Fin Zs[k].m → ℝ, (∀ j, |x j| ≤ 1) ∧ ∀ i : Fin n, q i =
        toReal (Zs[k].c.getD i zero) +
          ∑ j : Fin Zs[k].m, toReal ((Zs[k].G.getD i #[]).getD j zero) *
            x j}).Nonempty := by -- --- PROOF ---
  obtain ⟨x, -, hx⟩ := (Option.any_eq_true _ _).mp h
  -- an interior point of the one set is one of the larger intersection
  exact (ExactConZonotope.interiorCertified_sound hx).mono
    (interior_mono fun _ hq k hk => HostConZonotope.aux_member n Zs hk hq)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
