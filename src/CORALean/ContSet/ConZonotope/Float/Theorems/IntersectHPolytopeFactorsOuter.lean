module

public import CORALean.ContSet.ConZonotope.Float.Operations.IntersectHPolytopeFactors
public import CORALean.ContSet.ConZonotope.Float.Theorems.MemNominalSet
public import CORALean.ContSet.HPolytope.Float.Theorems.MemNominalIff
public import CORALean.ContSet.HPolytope.Float.Theorems.MemPadLeftNominalIff
public import CORALean.ContSet.HPolytope.Float.Theorems.MemStackRowsNominalIff
public import CORALean.ContSet.Interval.Float.Theorems.AbsLeMagnitude
public import CORALean.Global.LinProg.Certify.Theorems.CertifyAffineSound

@[expose] public section

/-!
# `ConZonotope.intersectHPolytopeFactors` holds the intersection

A common point keeps its factors. The checked bound `lb` is at most `aᵀ x`, so `aᵀ x` cut at `b` is
in `[lb, b]` and gives the factor of the row; the polytope's slack, the error boxes and the rounding
of the carried row are at most the slack stored with the row. In particular the test for emptiness
fails whenever a common point exists.

## Inputs
* `cZ` – float constrained zonotope
* `P` – halfspace polytope
* `x` – common point

## Hypotheses
* `hx` – the point lies in the set
* `hP` – the point lies in the polytope

## Conclusion
* a result is returned, and the point lies in it
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Pointwise FloatOps SoundFloatArithmetic InflatedContSet
open scoped Matrix

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

omit [ToRat 𝕋] in
/-- What an error can add to a row is at most `step_boxReach`. -/
private theorem aux_boxReach (a : Vec 𝕋 n) {I : Interval (Vec 𝕋 n)} {e : Vec ℝ n}
    (he : e ∈ I.toSet) : -- --- CONCL ---
    |∑ j, toReal (a j) * e j| ≤ toReal (ConZonotope.step_boxReach a I) := by -- --- PROOF ---
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (sum_le_sumUp _))
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul, ← toReal_absolute]
  exact (mul_le_mul_of_nonneg_left (Interval.abs_le_magnitude he j)
    (by rw [toReal_absolute]; exact abs_nonneg _)).trans (mul_le_mulUp _ _)

omit [ToRat 𝕋] in
/-- Carrying a row onto the factors rounds off at most `step_carryGap`. -/
private theorem aux_carry (cZ : ConZonotope 𝕋 (Vec 𝕋 n)) (a : Vec 𝕋 n) {β : Vec ℝ cZ.h}
    (hβ : ∀ j, |β j| ≤ 1) : -- --- CONCL ---
    |∑ j, toReal (dotDown a (cZ.G j)) * β j
        - ∑ j, (∑ i, toReal (a i) * toReal (cZ.G j i)) * β j|
      ≤ toReal (cZ.step_carryGap a) := by -- --- PROOF ---
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (sum_le_sumUp _))
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 := dotDown_le a (cZ.G j)
  have h2 := le_dotUp a (cZ.G j)
  have h3 := sub_le_subUp (dotUp a (cZ.G j)) (dotDown a (cZ.G j))
  rw [← sub_mul, abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) (hβ j)).trans ?_
  rw [abs_le]
  constructor <;> linarith

omit [ToRat 𝕋] in
/-- A row at `c + G β`, split into its value at `c` and the carried row at `β`. -/
private theorem aux_split (cZ : ConZonotope 𝕋 (Vec 𝕋 n)) (a : Vec 𝕋 n) {β : Vec ℝ cZ.h}
    {y : Vec ℝ n} (hy : ∀ i, y i = toReal (cZ.c i) + ∑ j, toReal (cZ.G j i) * β j) :
    ∑ i, toReal (a i) * y i = ∑ i, toReal (a i) * toReal (cZ.c i)
      + ∑ j, (∑ i, toReal (a i) * toReal (cZ.G j i)) * β j := by
  simp only [hy, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))]
  simp only [mul_assoc]

omit [ToRat 𝕋] in
/-- A row value at `y`, from its value at the polytope's nominal point `p`. -/
private theorem aux_row (cZ : ConZonotope 𝕋 (Vec 𝕋 n)) (P : HPolytope 𝕋 (Vec 𝕋 n))
    (a : Vec 𝕋 n) (slack : 𝕋) {y e p f : Vec ℝ n} (he : e ∈ cZ.I_error.toSet)
    (hf : f ∈ P.I_error.toSet) (h : y + e = p + f) : -- --- CONCL ---
    |toReal slack| + |∑ i, toReal (a i) * y i - ∑ i, toReal (a i) * p i|
      ≤ toReal (cZ.step_rowReach P a slack) := by -- --- PROOF ---
  have h1 := abs_le.mp (aux_boxReach a he)
  have h2 := abs_le.mp (aux_boxReach a hf)
  -- the slack and the two boxes, added up
  have h3 := add_le_addUp (absolute slack) (addUp (ConZonotope.step_boxReach a cZ.I_error)
    (ConZonotope.step_boxReach a P.I_error))
  have h4 := add_le_addUp (ConZonotope.step_boxReach a cZ.I_error)
    (ConZonotope.step_boxReach a P.I_error)
  rw [toReal_absolute] at h3
  have h5 : ∑ i, toReal (a i) * y i - ∑ i, toReal (a i) * p i
      = ∑ i, toReal (a i) * f i - ∑ i, toReal (a i) * e i := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := congrFun h i
    simp only [Pi.add_apply] at this
    linear_combination toReal (a i) * this
  -- the two errors differ by at most both boxes
  rw [h5]
  have : |∑ i, toReal (a i) * f i - ∑ i, toReal (a i) * e i|
      ≤ toReal (ConZonotope.step_boxReach a cZ.I_error)
        + toReal (ConZonotope.step_boxReach a P.I_error) := by
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  unfold ConZonotope.step_rowReach
  linarith

omit [ToRat 𝕋] in
/-- The factors of a common point meet the rows of the equalities. -/
private theorem aux_equalities (cZ : ConZonotope 𝕋 (Vec 𝕋 n)) (P : HPolytope 𝕋 (Vec 𝕋 n))
    {β : Vec ℝ cZ.h} {y e p f : Vec ℝ n} (hβ : ∀ j, |β j| ≤ 1) (hβP : β ∈ cZ.P.nominal.toSet)
    (hy : ∀ i, y i = toReal (cZ.c i) + ∑ j, toReal (cZ.G j i) * β j)
    (he : e ∈ cZ.I_error.toSet) (hf : f ∈ P.I_error.toSet) (h : y + e = p + f)
    (hp : p ∈ P.nominal.toSet) : -- --- CONCL ---
    β ∈ (cZ.step_withEqualities P).P.nominal.toSet := by -- --- PROOF ---
  refine HPolytope.mem_stackRows_nominal_iff.mpr ⟨hβP, HPolytope.mem_nominal_iff.mpr
    ⟨fun i => i.elim0, fun i => le_trans ?_ (le_abs_self _)⟩⟩
  have hrow := (HPolytope.mem_nominal_iff.mp hp).2 i
  have hr := aux_row cZ P (P.Ae i) (P.be_error i) he hf h
  have hs := aux_split cZ (P.Ae i) hy
  have hc := aux_carry cZ (P.Ae i) hβ
  -- the rounding of the right-hand side
  have c1 := dotDown_le (P.Ae i) cZ.c
  have c2 := le_dotUp (P.Ae i) cZ.c
  have b1 := subDown_le_sub (P.be i) (dotUp (P.Ae i) cZ.c)
  have b2 := sub_le_subUp (P.be i) (dotDown (P.Ae i) cZ.c)
  have b3 := sub_le_subUp (subUp (P.be i) (dotDown (P.Ae i) cZ.c))
    (subDown (P.be i) (dotUp (P.Ae i) cZ.c))
  have a1 := add_le_addUp (cZ.step_rowReach P (P.Ae i) (P.be_error i))
    (addUp (subUp (subUp (P.be i) (dotDown (P.Ae i) cZ.c)) (subDown (P.be i)
      (dotUp (P.Ae i) cZ.c))) (cZ.step_carryGap (P.Ae i)))
  have a2 := add_le_addUp (subUp (subUp (P.be i) (dotDown (P.Ae i) cZ.c)) (subDown (P.be i)
      (dotUp (P.Ae i) cZ.c))) (cZ.step_carryGap (P.Ae i))
  -- all of it together
  have hm : (toRealMat P.Ae *ᵥ p) i = ∑ j, toReal (P.Ae i j) * p j := rfl
  rw [hm] at hrow
  show |∑ j, toReal (dotDown (P.Ae i) (cZ.G j)) * β j
    - toReal (subDown (P.be i) (dotUp (P.Ae i) cZ.c))| ≤ toReal (addUp _ (addUp _ _))
  obtain ⟨r1, r2⟩ := abs_le.mp hrow
  obtain ⟨q1, q2⟩ := abs_le.mp (le_refl
    |∑ i_1, toReal (P.Ae i i_1) * y i_1 - ∑ i_1, toReal (P.Ae i i_1) * p i_1|)
  obtain ⟨k1, k2⟩ := abs_le.mp hc
  rw [abs_le]
  constructor <;> linarith

omit [ToRat 𝕋] in
/-- The factors of a point are a point of the program. -/
private theorem aux_feasible {h : ℕ} (Q : HPolytope 𝕋 (Vec 𝕋 h)) {β : Vec ℝ h}
    (hβ : ∀ j, |β j| ≤ 1) (h1 : ∀ i, (toRealMat Q.A *ᵥ β) i ≤ toReal (Q.b i))
    (h2 : ∀ i, (toRealMat Q.Ae *ᵥ β) i = toReal (Q.be i)) : -- --- CONCL ---
    β ∈ (ConZonotope.step_factorProgram Q).Feasible := by -- --- PROOF ---
  -- an entry of a matrix stored row by row
  have key : ∀ {r : ℕ} (M : Mat 𝕋 r h) {i : ℕ} (hi : i < r) (j : Fin h),
      (Array.ofFn fun k : Fin (r * h) => M (finProdFinEquiv.symm k).1
        (finProdFinEquiv.symm k).2).getD (i * h + j) zero = M ⟨i, hi⟩ j := by
    intro r M i hi j
    have hlt : i * h + j < r * h := by
      have := Nat.mul_le_mul_right h (Nat.succ_le_of_lt hi)
      rw [Nat.succ_mul] at this
      omega
    have hq : finProdFinEquiv.symm (⟨_, hlt⟩ : Fin (r * h)) = (⟨i, hi⟩, j) := by
      rw [Equiv.symm_apply_eq]
      ext
      simp [finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm]
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hlt, dif_pos, Option.getD_some,
      hq]
  refine ⟨fun i => ?_, fun i => ?_, fun j => ⟨fun l hl => ?_, fun u hu => ?_⟩⟩
  -- the inequality rows
  · have hi : (i : ℕ) < Q.m := by
      have := i.isLt
      simp only [LinProg.rowsIneq, ConZonotope.step_factorProgram, Array.size_ofFn] at this
      split at this <;> omega
    have hb : (ConZonotope.step_factorProgram Q).bineq.getD i zero = Q.b ⟨i, hi⟩ := by
      simp [ConZonotope.step_factorProgram, Array.getD_eq_getD_getElem?, hi]
    rw [hb]
    refine le_trans (le_of_eq ?_) (h1 ⟨i, hi⟩)
    exact Finset.sum_congr rfl fun j _ => congrArg (fun t => toReal t * β j) (key Q.A hi j)
  -- the equality rows
  · have hi : (i : ℕ) < Q.me := by
      have := i.isLt
      simp only [LinProg.rowsEq, ConZonotope.step_factorProgram, Array.size_ofFn] at this
      split at this <;> omega
    have hb : (ConZonotope.step_factorProgram Q).beq.getD i zero = Q.be ⟨i, hi⟩ := by
      simp [ConZonotope.step_factorProgram, Array.getD_eq_getD_getElem?, hi]
    rw [hb]
    refine Eq.trans ?_ (h2 ⟨i, hi⟩)
    exact Finset.sum_congr rfl fun j _ => congrArg (fun t => toReal t * β j) (key Q.Ae hi j)
  -- the bounds of a factor
  · change Fin h at j
    have : l = neg one := by
      simp only [LinProg.lowerAt, ConZonotope.step_factorProgram] at hl
      split at hl
      · simpa [Array.getD_eq_getD_getElem?, j.isLt] using hl.symm
      · simp at hl
    rw [this, toReal_neg, toReal_one]
    exact (abs_le.mp (hβ j)).1
  · change Fin h at j
    have : u = one := by
      simp only [LinProg.upperAt, ConZonotope.step_factorProgram] at hu
      split at hu
      · simpa [Array.getD_eq_getD_getElem?, j.isLt] using hu.symm
      · simp at hu
    rw [this, toReal_one]
    exact (abs_le.mp (hβ j)).2

/-- The factors meet the rows kept for the program. -/
private theorem aux_exactRows {h : ℕ} {Q : HPolytope 𝕋 (Vec 𝕋 h)} {β : Vec ℝ h}
    (hβ : ∀ j, |β j| ≤ 1) (hQ : β ∈ Q.nominal.toSet) : -- --- CONCL ---
    β ∈ (ConZonotope.step_factorProgram
      (ConZonotope.step_exactRows Q)).Feasible := by -- --- PROOF ---
  by_cases h0 : (((List.finRange Q.m).all fun i => (ToRat.toRat (Q.b_error i) = 0 : Bool)) &&
      (List.finRange Q.me).all fun i => (ToRat.toRat (Q.be_error i) = 0 : Bool)) = true
  · rw [ConZonotope.step_exactRows, if_pos h0]
    have hzero : ∀ a : 𝕋, ToRat.toRat a = 0 → toReal a = 0 := fun a ha => by
      rw [← ToRat.toReal_toRat a, ha, Rat.cast_zero]
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_finRange,
      forall_const] at h0
    obtain ⟨h1, h2⟩ := HPolytope.mem_nominal_iff.mp hQ
    refine aux_feasible Q hβ (fun i => ?_) fun i => ?_
    · simpa [hzero _ (h0.1 i)] using h1 i
    · have := h2 i
      rw [hzero _ (h0.2 i), abs_zero] at this
      exact sub_eq_zero.mp (abs_nonpos_iff.mp this)
  · rw [ConZonotope.step_exactRows, if_neg h0]
    exact aux_feasible _ hβ (fun i => i.elim0) fun i => i.elim0

/-- The checked bound: no claim that the factors do not exist, and at most the value of the row. -/
private theorem aux_lowerBound (cZ : ConZonotope 𝕋 (Vec 𝕋 n)) (a : Vec 𝕋 n) {β : Vec ℝ cZ.h}
    {y : Vec ℝ n} (hβ : ∀ j, |β j| ≤ 1) (hβP : β ∈ cZ.P.nominal.toSet)
    (hy : ∀ i, y i = toReal (cZ.c i) + ∑ j, toReal (cZ.G j i) * β j) : -- --- CONCL ---
    (cZ.step_lowerBound a).1 = false
      ∧ toReal (cZ.step_lowerBound a).2 ≤ ∑ i, toReal (a i) * y i := by -- --- PROOF ---
  -- the box of the factors
  have hbox : toReal (subDown (dotDown a cZ.c) (sumUp fun j =>
      maximum (absolute (dotDown a (cZ.G j))) (absolute (dotUp a (cZ.G j)))))
      ≤ ∑ i, toReal (a i) * y i := by
    rw [aux_split cZ a hy]
    have h1 := subDown_le_sub (dotDown a cZ.c) (sumUp fun j =>
      maximum (absolute (dotDown a (cZ.G j))) (absolute (dotUp a (cZ.G j))))
    have h2 := dotDown_le a cZ.c
    have h3 := sum_le_sumUp fun j =>
      maximum (absolute (dotDown a (cZ.G j))) (absolute (dotUp a (cZ.G j)))
    -- every factor is in `[-1, 1]`
    have h4 : -(∑ j, toReal (maximum (absolute (dotDown a (cZ.G j)))
        (absolute (dotUp a (cZ.G j))))) ≤ ∑ j, (∑ i, toReal (a i) * toReal (cZ.G j i)) * β j := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [toReal_maximum, toReal_absolute, toReal_absolute]
      have k1 := dotDown_le a (cZ.G j)
      have k2 := le_dotUp a (cZ.G j)
      have k3 := abs_le_max_abs_abs k1 k2
      have k4 : |(∑ i, toReal (a i) * toReal (cZ.G j i)) * β j|
          ≤ |∑ i, toReal (a i) * toReal (cZ.G j i)| := by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hβ j)
      linarith [(abs_le.mp (k4.trans k3)).1]
    linarith
  -- the answer of the check, whose first entry is that of `a`
  unfold ConZonotope.step_lowerBound
  dsimp only
  split
  · next r rs hr =>
    have hc := LinProg.certifyAffine_sound _ _ _ _ hr r List.mem_cons_self
    have hF := aux_exactRows hβ hβP
    refine ⟨?_, ?_⟩
    · by_contra h
      rw [Bool.not_eq_false] at h
      exact absurd (hc.2.2.2 h ▸ hF) (Set.notMem_empty _)
    · cases hv : r.2.lower with
      | none => exact hbox
      | some v =>
        refine (hc.1 v hv _ hF).trans (le_of_eq ?_)
        -- the first answer is that of `a`
        have hd : r.1 = Array.ofFn a := by
          unfold LinProg.certifyAffine at hr
          -- with or without variables, the first answer carries the first direction
          split at hr <;>
          · rcases hq : LinProg.certifyExact (𝕋 := 𝕋) _ _ with m | qs
            · rw [hq] at hr; cases hr
            · rw [hq] at hr
              rcases qs with _ | ⟨q, qs⟩
              · cases hr
              · cases hr; rfl
        -- the arrays read back
        rw [hd]
        show ∑ i : Fin (Array.ofFn cZ.c).size, _ = _
        rw [← Equiv.sum_comp (finCongr (Array.size_ofFn (f := cZ.c)).symm)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hy i]
        have e1 : (Array.ofFn a).getD i zero = a i := by simp [Array.getD_eq_getD_getElem?]
        have e2 : (Array.ofFn cZ.c).getD i zero = cZ.c i := by
          simp [Array.getD_eq_getD_getElem?]
        have e3 : ∀ j : Fin cZ.h, ((Array.ofFn fun i => Array.ofFn fun j => cZ.G j i).getD i
            #[]).getD j zero = cZ.G j i := fun j => by simp [Array.getD_eq_getD_getElem?]
        show toReal ((Array.ofFn a).getD i zero) * (toReal ((Array.ofFn cZ.c).getD i zero)
          + ∑ j : Fin cZ.h, toReal (((Array.ofFn fun i => Array.ofFn fun j => cZ.G j i).getD i
            #[]).getD j zero) * β j) = _
        simp only [e1, e2, e3]
  · exact ⟨rfl, hbox⟩

omit [ToRat 𝕋] in
/-- A value between `l` and `b` is `(b + l) / 2 - θ (b - l) / 2`. -/
private theorem aux_slope {l b t : ℝ} (h1 : l ≤ t) (h2 : t ≤ b) : -- --- CONCL ---
    ∃ θ : ℝ, |θ| ≤ 1 ∧ t + θ * ((l - b) / 2) = (b + l) / 2 := by -- --- PROOF ---
  rcases (h1.trans h2).eq_or_lt with h | h
  · exact ⟨0, by simp, by linarith⟩
  · have hp : 0 < (b - l) / 2 := by linarith
    refine ⟨(t - (b + l) / 2) / ((b - l) / 2), ?_, ?_⟩
    · rw [abs_div, abs_of_pos hp, div_le_one hp, abs_le]
      constructor <;> linarith
    · field_simp
      ring

omit [ToRat 𝕋] in
/-- The factors of a common point, with one more per inequality, meet the rows of the result. -/
private theorem aux_cuts (cZ : ConZonotope 𝕋 (Vec 𝕋 n)) (P : HPolytope 𝕋 (Vec 𝕋 n))
    (lb : Vec 𝕋 P.m) {β : Vec ℝ cZ.h} {y e : Vec ℝ n} {p f : Vec ℝ n}
    (hβ : ∀ j, |β j| ≤ 1) (hβP : β ∈ cZ.P.nominal.toSet)
    (hy : ∀ i, y i = toReal (cZ.c i) + ∑ j, toReal (cZ.G j i) * β j)
    (he : e ∈ cZ.I_error.toSet) (hf : f ∈ P.I_error.toSet) (h : y + e = p + f)
    (hp : p ∈ P.nominal.toSet) (hlb : ∀ i, toReal (lb i) ≤ toReal (P.b i))
    (hlow : ∀ i, toReal (lb i) ≤ ∑ j, toReal (P.A i j) * y j) : -- --- CONCL ---
    y + e ∈ (cZ.step_withCuts P lb).toSet := by -- --- PROOF ---
  -- the value of a row, cut at its bound, and its factor
  have hθ := fun i => aux_slope (le_min (hlow i) (hlb i))
    (min_le_right (∑ j, toReal (P.A i j) * y j) (toReal (P.b i)))
  choose θ hθ1 hθ using hθ
  refine ⟨y, ConZonotope.mem_nominalSet_iff.mpr ⟨Fin.append β θ, ?_, ?_, ?_⟩, e, he, rfl⟩
  · exact fun j => Fin.addCases (fun k => by simpa using hβ k) (fun k => by simpa using hθ1 k) j
  · refine HPolytope.mem_stackRows_nominal_iff.mpr
      ⟨HPolytope.mem_padLeft_nominal_iff.mpr (by rwa [blockLeft_append]),
        HPolytope.mem_nominal_iff.mpr ⟨fun i => i.elim0, fun i => le_trans ?_ (le_abs_self _)⟩⟩
    change Fin P.m at i
    have hrow := (HPolytope.mem_nominal_iff.mp hp).1 i
    have hr := aux_row cZ P (P.A i) (P.b_error i) he hf h
    have hs := aux_split cZ (P.A i) hy
    have hc := aux_carry cZ (P.A i) hβ
    have hm : (toRealMat P.A *ᵥ p) i = ∑ j, toReal (P.A i j) * p j := rfl
    rw [hm] at hrow
    -- the row leaves its bound by at most the reach
    have hcut : |∑ j, toReal (P.A i j) * y j
        - min (∑ j, toReal (P.A i j) * y j) (toReal (P.b i))|
          ≤ toReal (cZ.step_rowReach P (P.A i) (P.b_error i)) := by
      have k := le_abs_self (∑ j, toReal (P.A i j) * y j - ∑ j, toReal (P.A i j) * p j)
      have k' := abs_nonneg (∑ j, toReal (P.A i j) * y j - ∑ j, toReal (P.A i j) * p j)
      have k'' := abs_nonneg (toReal (P.b_error i))
      rcases min_cases (∑ j, toReal (P.A i j) * y j) (toReal (P.b i)) with ⟨hq, _⟩ | ⟨hq, _⟩ <;>
        rw [hq, abs_le] <;> constructor <;> linarith
    -- the rounding of the slope and of the right-hand side
    have s1 := subDown_le_sub (lb i) (P.b i)
    have s2 := sub_le_subUp (lb i) (P.b i)
    have s3 := sub_le_subUp (half (subUp (lb i) (P.b i))) (half (subDown (lb i) (P.b i)))
    -- the right-hand side
    have m1 := addDown_le_add (P.b i) (lb i)
    have m2 := add_le_addUp (P.b i) (lb i)
    have c1 := dotDown_le (P.A i) cZ.c
    have c2 := le_dotUp (P.A i) cZ.c
    have b1 := subDown_le_sub (half (addDown (P.b i) (lb i))) (dotUp (P.A i) cZ.c)
    have b2 := sub_le_subUp (half (addUp (P.b i) (lb i))) (dotDown (P.A i) cZ.c)
    have b3 := sub_le_subUp (subUp (half (addUp (P.b i) (lb i))) (dotDown (P.A i) cZ.c))
      (subDown (half (addDown (P.b i) (lb i))) (dotUp (P.A i) cZ.c))
    -- the slack of the row, added up
    have a1 := add_le_addUp (cZ.step_carryGap (P.A i))
      (subUp (half (subUp (lb i) (P.b i))) (half (subDown (lb i) (P.b i))))
    have a2 := add_le_addUp (addUp (cZ.step_carryGap (P.A i))
      (subUp (half (subUp (lb i) (P.b i))) (half (subDown (lb i) (P.b i)))))
      (subUp (subUp (half (addUp (P.b i) (lb i))) (dotDown (P.A i) cZ.c))
        (subDown (half (addDown (P.b i) (lb i))) (dotUp (P.A i) cZ.c)))
    have a3 := add_le_addUp (cZ.step_rowReach P (P.A i) (P.b_error i))
      (addUp (addUp (cZ.step_carryGap (P.A i))
        (subUp (half (subUp (lb i) (P.b i))) (half (subDown (lb i) (P.b i)))))
        (subUp (subUp (half (addUp (P.b i) (lb i))) (dotDown (P.A i) cZ.c))
          (subDown (half (addDown (P.b i) (lb i))) (dotUp (P.A i) cZ.c))))
    simp only [toReal_half] at s3 b1 b2
    -- the stored slope against the exact one, at the factor
    have hsl : |toReal (half (subDown (lb i) (P.b i))) * θ i
        - θ i * ((toReal (lb i) - toReal (P.b i)) / 2)|
        ≤ toReal (subUp (half (subUp (lb i) (P.b i))) (half (subDown (lb i) (P.b i)))) := by
      rw [toReal_half, mul_comm (θ i), ← sub_mul, abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) (hθ1 i)).trans ?_
      rw [abs_le]
      constructor <;> linarith
    -- the row at the factors
    have hsum : (toRealMat (fun i' => Fin.append (fun j => dotDown (P.A i') (cZ.G j))
          fun l => if l = i' then half (subDown (lb i') (P.b i')) else zero)
          *ᵥ Fin.append β θ) i
        = ∑ j, toReal (dotDown (P.A i) (cZ.G j)) * β j
          + toReal (half (subDown (lb i) (P.b i))) * θ i := by
      show ∑ j, toReal (Fin.append (fun j => dotDown (P.A i) (cZ.G j)) (fun l : Fin P.m =>
        if l = i then half (subDown (lb i) (P.b i)) else zero) j) * Fin.append β θ j = _
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp
      · intro l _ hl; simp [hl, toReal_zero]
      · simp
    -- everything together
    refine le_trans (le_of_eq (congrArg (fun t => |t - _|) hsum)) ?_
    show |_ - toReal (subDown (half (addDown (P.b i) (lb i))) (dotUp (P.A i) cZ.c))|
      ≤ toReal (addUp _ (addUp (addUp _ _) _))
    obtain ⟨k1, k2⟩ := abs_le.mp hc
    obtain ⟨u1, u2⟩ := abs_le.mp hcut
    obtain ⟨v1, v2⟩ := abs_le.mp hsl
    have ht := hθ i
    rw [abs_le]
    constructor <;> linarith
  · intro i
    rw [hy i]
    congr 1
    show _ = ∑ j, toReal (Fin.append cZ.G (fun _ _ => zero) j i) * Fin.append β θ j
    rw [Fin.sum_univ_add]
    simp [toReal_zero]


-- =======================================  MAIN THEOREM  ======================================= --

/-- A common point of `cZ` and `P`: the test does not claim emptiness, and the result holds it. -/
theorem ConZonotope.intersectHPolytopeFactors_outer (cZ : ConZonotope 𝕋 (Vec 𝕋 n))
    (P : HPolytope 𝕋 (Vec 𝕋 n)) {x : Vec ℝ n} (hx : x ∈ cZ.toSet)
    (hP : x ∈ P.toSet) : -- --- CONCL ---
    ∃ R, cZ.intersectHPolytopeFactors P = some R ∧ x ∈ R.toSet := by -- --- PROOF ---
  obtain ⟨y, hyn, e, he, rfl⟩ := hx
  obtain ⟨p, hp, f, hf, h⟩ := hP
  obtain ⟨β, hβ, hβP, hy⟩ := ConZonotope.mem_nominalSet_iff.mp hyn
  -- the factors meet the equalities, and every row is at least its checked bound
  have hE := aux_equalities cZ P hβ hβP hy he hf h.symm hp
  have hlow := fun i => aux_lowerBound (cZ.step_withEqualities P) (P.A i) hβ hE hy
  unfold ConZonotope.intersectHPolytopeFactors
  dsimp only
  rw [if_neg]
  · refine ⟨_, rfl, aux_cuts (cZ.step_withEqualities P) P _ hβ hE hy he hf h.symm hp
      (fun i => ?_) fun i => ?_⟩
    · rw [toReal_minimum]; exact min_le_right _ _
    · rw [toReal_minimum]
      refine (min_le_left _ _).trans ?_
      simpa using (hlow i).2
  -- no row proves the sets disjoint
  · rw [List.any_eq_true]
    rintro ⟨i, -, hi⟩
    simp only [Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta, (hlow i).1, Bool.false_or] at hi
    have h1 := toReal_lt_of_ltStrict hi
    have h2 := add_le_addUp (P.b i) ((cZ.step_withEqualities P).step_rowReach P (P.A i)
      (P.b_error i))
    have h3 := aux_row (cZ.step_withEqualities P) P (P.A i) (P.b_error i) he hf h.symm
    have h4 := (HPolytope.mem_nominal_iff.mp hp).1 i
    have hm : (toRealMat P.A *ᵥ p) i = ∑ j, toReal (P.A i j) * p j := rfl
    rw [hm] at h4
    linarith [(hlow i).2,
      le_abs_self (∑ j, toReal (P.A i j) * y j - ∑ j, toReal (P.A i j) * p j)]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
