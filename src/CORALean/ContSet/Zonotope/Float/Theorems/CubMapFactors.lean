module

public import CORALean.ContSet.Zonotope.Float.Theorems.AbsorbRoundingIfAnyNominal
public import CORALean.ContSet.Zonotope.Float.Theorems.CubMapMonomialBracket
public import CORALean.ContSet.Zonotope.Float.Theorems.MemGeneratorError
public import CORALean.ContSet.Zonotope.Real.Theorems.CubMapCoeff

@[expose] public section

/-!
# The factors at which `Zonotope.cubMap` holds the image of a point

The image of the point of factors `β` of the operand (its box made into generators,
`absorbRoundingIfAny`) is a point of the result, and the linear monomials' factors, the first
`N` columns for `N` operand factors, are `β` again. A constrained operand reads its constraints
off them.

## Inputs
* `T` – cubic tensor
* `Z` – zonotope
* `β` – factors of the operand

## Hypotheses
* `hβ` – `β` lies in the unit cube

## Conclusion
* the image is in the result at factors that hold `β` on the linear monomials
-/

-- Authors:       Claude Opus 5.5, Claude Opus 5.6, Claude Sonnet 5.6
-- Written:       12-October-2026
-- Last update:   28-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix FloatOps SoundFloatArithmetic InflatedContSet

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A sum over all triples that is `0` off the kept ones, over the kept ones. -/
private theorem Zonotope.aux_sum_kept (N : ℕ) (f : Fin ((N + 1) * (N + 1) * (N + 1)) → ℝ)
    (hf : ∀ l, let t := Real.Zonotope.cubIdx (N + 1) (N + 1) (N + 1) l
      ¬(t.1.1 ≤ t.1.2 ∧ t.1.2 ≤ t.2 ∧ ¬(t.1.1 = 0 ∧ t.1.2 = 0 ∧ t.2 = 0)) →
        f l = 0) : -- --- CONCL ---
    ∑ l, f l = ∑ l : Fin (Zonotope.step_cubMapKept N).size,
      f (Zonotope.step_cubMapKept N)[l] := by -- --- PROOF ---
  -- the kept triples as a list without repetitions
  have h : ∑ l : Fin (Zonotope.step_cubMapKept N).toList.length,
        f (Zonotope.step_cubMapKept N).toList[l.1]
      = ((Zonotope.step_cubMapKept N).toList.map f).sum :=
    Fin.sum_univ_fun_getElem _ _
  refine Eq.trans ?_ h.symm
  rw [Zonotope.step_cubMapKept, List.toList_toArray]
  rw [← List.sum_toFinset _ ((List.nodup_finRange _).filter _), List.toFinset_filter,
    List.toFinset_finRange]
  refine (Finset.sum_filter_of_ne fun l _ hl => ?_).symm
  by_contra hc
  exact hl (hf l fun ht => hc (decide_eq_true ht))

/-- The stored center of output `i`, both roundings. -/
private def Zonotope.aux_center (T : Fin m → Fin n → Mat 𝕋 n n) (Y : Zonotope (Vec 𝕋 n))
    (i : Fin m) : 𝕋 × 𝕋 :=
  Zonotope.step_cubMapCenter (Zonotope.step_cubMapListQuad (T i) (Fin.cons Y.c Y.G))

/-- The stored generator of the triple `l`, both roundings. -/
private def Zonotope.aux_gen (T : Fin m → Fin n → Mat 𝕋 n n) (Y : Zonotope (Vec 𝕋 n))
    (l : Fin ((Y.h + 1) * (Y.h + 1) * (Y.h + 1))) (i : Fin m) : 𝕋 × 𝕋 :=
  Zonotope.step_cubMapGen (Zonotope.step_cubMapListQuad (T i) (Fin.cons Y.c Y.G)) l

omit [SoundFloatArithmetic 𝕋] in
/-- The stored tables hold what they tabulate. -/
private theorem Zonotope.aux_core_eq (T : Fin m → Fin n → Mat 𝕋 n n)
    (Y : Zonotope (Vec 𝕋 n)) : -- --- CONCL ---
    Zonotope.step_cubMapCore T Y =
      { h := (Zonotope.step_cubMapKept Y.h).size
        c := fun i => (Zonotope.aux_center T Y i).1
        G := fun l i => (Zonotope.aux_gen T Y (Zonotope.step_cubMapKept Y.h)[l] i).1
        I_error := (Interval.residual (fun i => (Zonotope.aux_center T Y i).1)
            (fun i => (Zonotope.aux_center T Y i).2)
            (fun i => (Zonotope.aux_center T Y i).1)).plus
          (Zonotope.generatorError fun i (l : Fin (Zonotope.step_cubMapKept Y.h).size) =>
            subUp (Zonotope.aux_gen T Y (Zonotope.step_cubMapKept Y.h)[l] i).2
              (Zonotope.aux_gen T Y (Zonotope.step_cubMapKept Y.h)[l] i).1) } := by -- --- PROOF ---
  simp only [Zonotope.step_cubMapCore, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta,
    Interval.materialise_eq]
  rfl

/-- The exact center is between the two roundings of the stored one. -/
private theorem Zonotope.aux_center_between (T : Fin m → Fin n → Mat 𝕋 n n)
    (Y : Zonotope (Vec 𝕋 n)) (i : Fin m) : -- --- CONCL ---
    let r := (Real.Zonotope.cubMap (fun i k => toRealMat (T i k))
      (nominal Y : Real.Zonotope (Vec ℝ n))).c i
    toReal (Zonotope.aux_center T Y i).1 ≤ r
      ∧ r ≤ toReal (Zonotope.aux_center T Y i).2 := by -- --- PROOF ---
  intro r
  have hB := Zonotope.cubMapMonomial_bracket T Y i
  have e : r = Real.Zonotope.cubFold (fun i k => toRealMat (T i k))
        (nominal Y : Real.Zonotope (Vec ℝ n)) i 0 0 0
      + ∑ y : Fin Y.h, Real.Zonotope.cubFold (fun i k => toRealMat (T i k))
        (nominal Y : Real.Zonotope (Vec ℝ n)) i 0 y.succ y.succ / 2 := by
    rw [← Finset.sum_div, div_eq_inv_mul, ← one_div]; rfl
  rw [e]
  -- the constant monomial, and the sum of the halved squares
  refine ⟨le_trans (addDown_le_add _ _) (add_le_add (hB 0 0 0).1
      (le_trans (sumDown_le_sum _) (Finset.sum_le_sum fun y _ => ?_))),
    le_trans (add_le_add (hB 0 0 0).2
      (le_trans (Finset.sum_le_sum fun y _ => ?_) (sum_le_sumUp _))) (add_le_addUp _ _)⟩
  · rw [toReal_half]; linarith [(hB 0 y.succ y.succ).1]
  · rw [toReal_half]; linarith [(hB 0 y.succ y.succ).2]

/-- The stored generator of a kept triple is off the exact one by at most its gap. -/
private theorem Zonotope.aux_gen_close (T : Fin m → Fin n → Mat 𝕋 n n) (Y : Zonotope (Vec 𝕋 n))
    (i : Fin m) (l : Fin (Zonotope.step_cubMapKept Y.h).size) : -- --- CONCL ---
    let k := (Zonotope.step_cubMapKept Y.h)[l]
    |(Real.Zonotope.cubMap (fun i k => toRealMat (T i k))
          (nominal Y : Real.Zonotope (Vec ℝ n))).G k i - toReal (Zonotope.aux_gen T Y k i).1|
      ≤ toReal (subUp (Zonotope.aux_gen T Y k i).2
        (Zonotope.aux_gen T Y k i).1) := by -- --- PROOF ---
  intro k
  have hl : k ∈ Zonotope.step_cubMapKept Y.h := Array.getElem_mem _
  have ht := (List.mem_filter.mp (List.mem_toArray.mp hl)).2
  simp only [decide_eq_true_eq] at ht
  refine le_trans ?_ (sub_le_subUp _ _)
  have e : (Real.Zonotope.cubMap (fun i k => toRealMat (T i k))
    (nominal Y : Real.Zonotope (Vec ℝ n))).G k i = _ := if_pos ht
  rw [e]
  -- the coefficient, halved for a square
  simp only [Zonotope.aux_gen, Zonotope.step_cubMapGen]
  generalize Real.Zonotope.cubIdx (Y.h + 1) (Y.h + 1) (Y.h + 1) k = t
  have hb := Zonotope.cubMapMonomial_bracket T Y i t.1.1 t.1.2 t.2
  split_ifs
  · simp only [toReal_half]
    rw [abs_of_nonneg] <;> linarith [hb.1, hb.2]
  · rw [abs_of_nonneg] <;> linarith [hb.1, hb.2]

/-- The exact image as the stored center and generators at `γ`, and what they miss. -/
private theorem Zonotope.aux_split (T : Fin m → Fin n → Mat 𝕋 n n) (Y : Zonotope (Vec 𝕋 n))
    (γ : Fin ((Y.h + 1) * (Y.h + 1) * (Y.h + 1)) → ℝ) (i : Fin m) : -- --- CONCL ---
    let cm := Real.Zonotope.cubMap (fun i k => toRealMat (T i k))
      (nominal Y : Real.Zonotope (Vec ℝ n))
    let kept := Zonotope.step_cubMapKept Y.h
    cm.c i + ∑ l, γ l * cm.G l i
      = toReal (Zonotope.aux_center T Y i).1
        + ∑ l : Fin kept.size, toReal (Zonotope.aux_gen T Y kept[l] i).1 * γ kept[l]
        + (cm.c i - toReal (Zonotope.aux_center T Y i).1
          + ∑ l : Fin kept.size,
            (cm.G kept[l] i - toReal (Zonotope.aux_gen T Y kept[l] i).1)
              * γ kept[l]) := by -- --- PROOF ---
  intro cm kept
  -- the triples left out add nothing
  have hk := Zonotope.aux_sum_kept Y.h (fun l => γ l * cm.G l i) fun l hl =>
    have e : cm.G l i = 0 := if_neg hl
    mul_eq_zero_of_right _ e
  refine (congrArg (cm.c i + ·) hk).trans ?_
  have hsplit : ∑ l : Fin kept.size, γ kept[l] * cm.G kept[l] i
      = ∑ l : Fin kept.size, toReal (Zonotope.aux_gen T Y kept[l] i).1 * γ kept[l]
        + ∑ l : Fin kept.size,
          (cm.G kept[l] i - toReal (Zonotope.aux_gen T Y kept[l] i).1) * γ kept[l] := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  refine (congrArg (cm.c i + ·) hsplit).trans ?_
  ring


/-- The kept monomials start with the linear ones `(0, 0, j)`. -/
private theorem Zonotope.aux_kept_linear (N s : ℕ) (hs : s < N) : -- --- CONCL ---
    ∃ h : s < (Zonotope.step_cubMapKept N).size,
      ((Zonotope.step_cubMapKept N)[s]'h).val = s + 1 := by -- --- PROOF ---
  set M := (N + 1) * (N + 1) * (N + 1) with hM
  have hNM : N + 1 ≤ M := by
    rw [hM, Nat.mul_assoc]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos N.succ_pos N.succ_pos)
  -- the test on the number of a triple
  let q : ℕ → Bool := fun k => if h : k < M then
      let t := Real.Zonotope.cubIdx (N + 1) (N + 1) (N + 1) ⟨k, h⟩
      t.1.1 ≤ t.1.2 ∧ t.1.2 ≤ t.2 ∧ ¬(t.1.1 = 0 ∧ t.1.2 = 0 ∧ t.2 = 0)
    else false
  have hval : (Zonotope.step_cubMapKept N).toList.map Fin.val = (List.range M).filter q := by
    rw [Zonotope.step_cubMapKept, List.toList_toArray, ← List.map_coe_finRange_eq_range,
      List.filter_map]
    refine congrArg _ (List.filter_congr fun l _ => ?_)
    simp [q]
  -- the triple of a number up to `N` is `(0, 0, k)`
  have htriple : ∀ k (hk : k < N + 1),
      Real.Zonotope.cubIdx (N + 1) (N + 1) (N + 1) ⟨k, lt_of_lt_of_le hk hNM⟩
        = ((0, 0), ⟨k, hk⟩) := by
    intro k hk
    rw [← Equiv.eq_symm_apply]
    refine Fin.ext ?_
    simp [Real.Zonotope.cubIdx, finProdFinEquiv]
  have hfirst : (List.range (N + 1)).filter q = List.range' 1 N := by
    rw [List.range_eq_range', List.range'_succ, List.filter_cons_of_neg]
    · refine List.filter_eq_self.mpr fun k hk => ?_
      rw [List.mem_range'_1] at hk
      have hkN : k < N + 1 := by omega
      have h0 : (⟨k, hkN⟩ : Fin (N + 1)) ≠ 0 := fun h => by
        have := congrArg Fin.val h
        simp at this
        omega
      simp only [q, dif_pos (lt_of_lt_of_le hkN hNM), htriple k hkN]
      simp [h0]
    · simp only [q, dif_pos (lt_of_lt_of_le N.succ_pos hNM), htriple 0 N.succ_pos]
      simp
  -- the first `N` kept numbers are `1, …, N`
  have hsplit : (List.range M).filter q
      = List.range' 1 N ++ (List.range' (N + 1) (M - (N + 1))).filter q := by
    rw [← hfirst, ← List.filter_append, List.range_eq_range', List.range_eq_range']
    have := List.range'_append_1 (s := 0) (m := N + 1) (n := M - (N + 1))
    rw [Nat.zero_add] at this
    rw [this, Nat.add_sub_cancel' hNM]
  have hget : ((Zonotope.step_cubMapKept N).toList.map Fin.val)[s]? = some (s + 1) := by
    rw [hval, hsplit, List.getElem?_append_left (by simpa using hs)]
    simp [hs, Nat.add_comm]
  rw [List.getElem?_map, Option.map_eq_some_iff] at hget
  obtain ⟨x, hx, hxv⟩ := hget
  obtain ⟨hlt, hxe⟩ := List.getElem?_eq_some_iff.mp hx
  refine ⟨by simpa using hlt, ?_⟩
  rw [← hxv, ← hxe]
  simp


-- =======================================  MAIN THEOREM  ======================================= --

theorem Zonotope.cubMap_factors (T : Fin m → Fin n → Mat 𝕋 n n) (Z : Zonotope (Vec 𝕋 n))
    (β : Fin Z.absorbRoundingIfAny.h → ℝ) (hβ : ∀ j, |β j| ≤ 1) : -- --- CONCL ---
    ∃ γ : Fin (Z.cubMap T).h → ℝ, (∀ l, |γ l| ≤ 1)
      ∧ (∀ (l : Fin (Z.cubMap T).h) (s : Fin Z.absorbRoundingIfAny.h),
          (l : ℕ) = s → γ l = β s)
      ∧ Z.absorbRoundingIfAny.h ≤ (Z.cubMap T).h
      ∧ ∃ e ∈ (Z.cubMap T).I_error.toSet,
        Real.PolyZonotope.cubEval (fun i k => toRealMat (T i k))
            (toRealVec Z.absorbRoundingIfAny.c
              + ∑ j, β j • toRealVec (Z.absorbRoundingIfAny.G j))
          = fun i => toReal ((Z.cubMap T).c i)
              + ∑ l, toReal ((Z.cubMap T).G l i) * γ l + e i := by -- --- PROOF ---
  unfold Zonotope.cubMap
  generalize Z.absorbRoundingIfAny = Y at β hβ ⊢
  -- the coefficients of the exact cubic map of the operand
  obtain ⟨γ, hγ, hlin, hq⟩ := Real.Zonotope.cubMap_coeff (fun i k => toRealMat (T i k))
    (nominal Y : Real.Zonotope (Vec ℝ n)) β hβ
  rw [Zonotope.aux_core_eq]
  have hlen : Y.h ≤ (Zonotope.step_cubMapKept Y.h).size := by
    by_contra hc
    obtain ⟨h, -⟩ := Zonotope.aux_kept_linear Y.h _ (not_le.mp hc)
    exact lt_irrefl _ h
  refine ⟨fun l => γ (Zonotope.step_cubMapKept Y.h)[l], fun l => hγ _, fun l s hl => ?_, hlen,
    ?_⟩
  -- column `s` is the monomial `(0, 0, s)`
  · obtain ⟨hlt, hv⟩ := Zonotope.aux_kept_linear Y.h s s.2
    have hidx : (Zonotope.step_cubMapKept Y.h)[(l : ℕ)]'l.2
        = (Real.Zonotope.cubIdx (Y.h + 1) (Y.h + 1) (Y.h + 1)).symm ((0, 0), s.succ) := by
      refine Fin.ext ?_
      simp only [hl, hv]
      simp [Real.Zonotope.cubIdx, finProdFinEquiv]
    exact (congrArg γ hidx).trans (hlin s)
  -- the image at the coefficients of the kept monomials, the gaps in the box
  · refine ⟨_, Interval.plus_outer _ _ ⟨_,
      Interval.sub_mem_residual (Zonotope.aux_center_between T Y), _,
      Zonotope.mem_generatorError (Zonotope.aux_gen_close T Y)
        (fun l => hγ (Zonotope.step_cubMapKept Y.h)[l]), rfl⟩, ?_⟩
    funext i
    have e := congrFun hq i
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e
    exact e.trans (Zonotope.aux_split T Y γ i)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
