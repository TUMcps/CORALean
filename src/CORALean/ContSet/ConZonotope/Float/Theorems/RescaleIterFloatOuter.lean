module

public import CORALean.ContSet.ConZonotope.Float.Operations.RescaleIterFloat
public import CORALean.ContSet.ConZonotope.Float.Theorems.RescaleOuter
public import CORALean.ContSet.ConZonotope.Float.Theorems.MemNominalSet
public import CORALean.ContSet.Interval.Float.Theorems.Basic
public import CORALean.ContSet.Interval.Float.Theorems.MulBetweenCorners
public import CORALean.ContSet.Interval.Float.Theorems.RdivideOuter

@[expose] public section

/-!
# `ConZonotope.rescaleIterFloat` encloses the constrained zonotope

For a feasible factor vector `ξ` in the unit box, every combination `yᵀ Ae ξ = yᵀ Ae ξ` of the
equality rows lies in the intervals formed for `y`, and each narrowing keeps `ξ` within the
ranges. So the ranges hold every feasible factor vector, which is what `rescale_outer` asks.

## Inputs
* `cZ` – float constrained zonotope
* `eps` – machine epsilon of the pivot tolerance
* `x` – point

## Hypotheses
* `hx` – the point lies in the set

## Conclusion
* a set is returned and holds the point, so none is returned only for an empty set
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n h : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The interval of one entry holds `y`. -/
private abbrev ConZonotope.aux_has (I : Interval (Vec 𝕋 1)) (y : ℝ) : Prop :=
  toReal (I.inf 0) ≤ y ∧ y ≤ toReal (I.sup 0)

omit [ToRat 𝕋] in
/-- The interval sum holds the sum. -/
private theorem ConZonotope.aux_plus {I J : Interval (Vec 𝕋 1)} {a b : ℝ}
    (ha : ConZonotope.aux_has I a) (hb : ConZonotope.aux_has J b) :
    ConZonotope.aux_has (Interval.plus I J) (a + b) :=
  ⟨(addDown_le_add _ _).trans (add_le_add ha.1 hb.1),
    (add_le_add ha.2 hb.2).trans (add_le_addUp _ _)⟩

omit [ToRat 𝕋] in
/-- The interval difference holds the difference. -/
private theorem ConZonotope.aux_minus {I J : Interval (Vec 𝕋 1)} {a b : ℝ}
    (ha : ConZonotope.aux_has I a) (hb : ConZonotope.aux_has J b) :
    ConZonotope.aux_has (Interval.minus I J) (a - b) :=
  ⟨(subDown_le_sub _ _).trans (sub_le_sub ha.1 hb.2),
    (sub_le_sub ha.2 hb.1).trans (sub_le_subUp _ _)⟩

omit [ToRat 𝕋] in
/-- The interval product holds the product. -/
private theorem ConZonotope.aux_times {I J : Interval (Vec 𝕋 1)} {a b : ℝ}
    (ha : ConZonotope.aux_has I a) (hb : ConZonotope.aux_has J b) :
    ConZonotope.aux_has (Interval.times I J) (a * b) :=
  Interval.mul_between_corners ha.1 ha.2 hb.1 hb.2

omit [ToRat 𝕋] in
private theorem ConZonotope.aux_pt (a : 𝕋) :
    ConZonotope.aux_has (ConZonotope.step_ptBox a) (toReal a) := ⟨le_rfl, le_rfl⟩

omit [ToRat 𝕋] in
private theorem ConZonotope.aux_zero :
    ConZonotope.aux_has (ConZonotope.step_ptBox (FloatOps.zero : 𝕋)) 0 := by
  have h := ConZonotope.aux_pt (FloatOps.zero : 𝕋)
  rwa [toReal_zero] at h

omit [ToRat 𝕋] in
private theorem ConZonotope.aux_div {I J : Interval (Vec 𝕋 1)} {y z : ℝ}
    (hI : ConZonotope.aux_has I y) (hJ : ConZonotope.aux_has J z)
    (h0 : ltStrict FloatOps.zero (J.inf 0) = true
      ∨ ltStrict (J.sup 0) FloatOps.zero = true) : -- --- CONCL ---
    ConZonotope.aux_has (I.rdivide J) (y / z) := by -- --- PROOF ---
  have mem : ∀ {K : Interval (Vec 𝕋 1)} {w : ℝ}, ConZonotope.aux_has K w →
      (fun _ => w : Vec ℝ 1) ∈ K.toSet := fun h i => by
    obtain rfl : i = 0 := Subsingleton.elim i 0
    exact h
  have h0' : ∀ i : Fin 1, ltStrict FloatOps.zero (J.inf i) = true
      ∨ ltStrict (J.sup i) FloatOps.zero = true :=
    fun i => by
      obtain rfl : i = 0 := Subsingleton.elim i 0
      exact h0
  exact Interval.rdivide_outer I J h0' (Set.mem_image2_of_mem (mem hI) (mem hJ)) 0

omit [ToRat 𝕋] in
/-- A left fold of interval sums holds the sum of the values. -/
private theorem ConZonotope.aux_foldl {α : Type} (L : List α) (g : α → Interval (Vec 𝕋 1))
    (v : α → ℝ) : -- --- CONCL ---
    ∀ (init : Interval (Vec 𝕋 1)) (w : ℝ), ConZonotope.aux_has init w →
    (∀ a ∈ L, ConZonotope.aux_has (g a) (v a)) →
    ConZonotope.aux_has (L.foldl (fun r a => Interval.plus r (g a)) init)
      (w + (L.map v).sum) := by -- --- PROOF ---
  induction L with
  | nil => intro init w hw _; simpa using hw
  | cons a L ih =>
    intro init w hw h
    have := ih (Interval.plus init (g a)) (w + v a)
      (ConZonotope.aux_plus hw (h a List.mem_cons_self))
      fun b hb => h b (List.mem_cons_of_mem _ hb)
    simpa [add_assoc] using this

/-- The ranges hold the factor vector. -/
private abbrev ConZonotope.aux_in (ξ : Vec ℝ h) (R : Vec 𝕋 h × Vec 𝕋 h) : Prop :=
  ∀ k, toReal (R.1 k) ≤ ξ k ∧ ξ k ≤ toReal (R.2 k)

omit [ToRat 𝕋] in
/-- `step_rest` holds `β - Σ_{k ≠ j} αₖ ξₖ`. -/
private theorem ConZonotope.aux_rest {α : Fin h → Interval (Vec 𝕋 1)} {β : Interval (Vec 𝕋 1)}
    {a : Fin h → ℝ} {b : ℝ} {ξ : Vec ℝ h} {R : Vec 𝕋 h × Vec 𝕋 h}
    (ha : ∀ k, ConZonotope.aux_has (α k) (a k)) (hb : ConZonotope.aux_has β b)
    (hR : ConZonotope.aux_in ξ R) (j : Fin h) : -- --- CONCL ---
    ConZonotope.aux_has (ConZonotope.step_rest α β R j)
      (b - (∑ k, a k * ξ k - a j * ξ j)) := by -- --- PROOF ---
  have hs := ConZonotope.aux_foldl ((List.finRange h).filter (· ≠ j)) _
    (fun k => a k * ξ k) _ 0 ConZonotope.aux_zero fun k _ =>
      ConZonotope.aux_times (ha k)
        (show ConZonotope.aux_has ⟨fun _ => R.1 k, fun _ => R.2 k⟩ (ξ k) from hR k)
  -- the filtered sum is the whole sum without `j`
  have hsum : (((List.finRange h).filter (· ≠ j)).map fun k => a k * ξ k).sum
      = ∑ k, a k * ξ k - a j * ξ j := by
    have hnd : ((List.finRange h).filter (· ≠ j)).Nodup := (List.nodup_finRange h).filter _
    have hset : ((List.finRange h).filter (· ≠ j)).toFinset = Finset.univ.erase j := by
      ext k
      simp
    rw [← List.sum_toFinset _ hnd, hset, Finset.sum_erase_eq_sub (Finset.mem_univ j)]
  rw [zero_add, hsum] at hs
  exact ConZonotope.aux_minus hb hs

omit [ToRat 𝕋] in
/-- Meeting factor `j` with bounds that hold it keeps the vector. -/
private theorem ConZonotope.aux_meet {ξ : Vec ℝ h} {R : Vec 𝕋 h × Vec 𝕋 h} {j : Fin h}
    {lo hi : 𝕋} (hR : ConZonotope.aux_in ξ R) (hlo : toReal lo ≤ ξ j)
    (hhi : ξ j ≤ toReal hi) : -- --- CONCL ---
    ∃ R', ConZonotope.step_meet R j lo hi = some R' ∧ ConZonotope.aux_in ξ R' := by -- --- PROOF ---
  have h1 : toReal (maximum (R.1 j) lo) ≤ ξ j := by
    rw [toReal_maximum]; exact max_le (hR j).1 hlo
  have h2 : ξ j ≤ toReal (minimum (R.2 j) hi) := by
    rw [toReal_minimum]; exact le_min (hR j).2 hhi
  have h3 : ¬ ltStrict (minimum (R.2 j) hi) (maximum (R.1 j) lo) = true := fun hc =>
    absurd (h1.trans h2) (not_le.mpr (toReal_lt_of_ltStrict hc))
  refine ⟨(Function.update R.1 j (maximum (R.1 j) lo),
    Function.update R.2 j (minimum (R.2 j) hi)),
    by simp only [ConZonotope.step_meet, if_neg h3], fun k => ?_⟩
  by_cases hk : k = j
  · subst hk
    simp only [Function.update_self]
    exact ⟨h1, h2⟩
  · simp only [Function.update_of_ne hk]
    exact hR k

omit [ToRat 𝕋] in
/-- An equality row narrows no feasible vector away. -/
private theorem ConZonotope.aux_narrowEq {α : Fin h → Interval (Vec 𝕋 1)} {β : Interval (Vec 𝕋 1)}
    {a : Fin h → ℝ} {b : ℝ} {ξ : Vec ℝ h} {R : Vec 𝕋 h × Vec 𝕋 h}
    (ha : ∀ k, ConZonotope.aux_has (α k) (a k)) (hb : ConZonotope.aux_has β b)
    (heq : ∑ k, a k * ξ k = b) (hR : ConZonotope.aux_in ξ R) (j : Fin h) : -- --- CONCL ---
    ∃ R', ConZonotope.step_narrowEq α β R j = some R'
      ∧ ConZonotope.aux_in ξ R' := by -- --- PROOF ---
  unfold ConZonotope.step_narrowEq
  split
  · next htest =>
    simp only [Bool.or_eq_true] at htest
    have hq := ConZonotope.aux_div (ConZonotope.aux_rest ha hb hR j) (ha j) htest
    -- the quotient is the factor itself
    have h0 : a j ≠ 0 := by
      rcases htest with t | t
      · have := toReal_lt_of_ltStrict t
        rw [toReal_zero] at this
        exact (this.trans_le (ha j).1).ne'
      · have := toReal_lt_of_ltStrict t
        rw [toReal_zero] at this
        exact ((ha j).2.trans_lt this).ne
    have e : (b - (∑ k, a k * ξ k - a j * ξ j)) / a j = ξ j := by
      rw [heq, sub_sub_cancel, mul_div_cancel_left₀ _ h0]
    rw [e] at hq
    exact ConZonotope.aux_meet hR hq.1 hq.2
  · exact ⟨R, rfl, hR⟩

omit [ToRat 𝕋] in
/-- A halfspace row narrows no feasible vector away. -/
private theorem ConZonotope.aux_narrowLe {a : Vec 𝕋 h} {b : 𝕋} {ξ : Vec ℝ h}
    {R : Vec 𝕋 h × Vec 𝕋 h} (hle : ∑ k, toReal (a k) * ξ k ≤ toReal b)
    (hR : ConZonotope.aux_in ξ R) (j : Fin h) : -- --- CONCL ---
    ∃ R', ConZonotope.step_narrowLe a b R j = some R'
      ∧ ConZonotope.aux_in ξ R' := by -- --- PROOF ---
  have hrest := ConZonotope.aux_rest (α := fun k => ConZonotope.step_ptBox (a k))
    (β := ConZonotope.step_ptBox b) (a := fun k => toReal (a k)) (b := toReal b)
    (fun k => ConZonotope.aux_pt (a k)) (ConZonotope.aux_pt b) hR j
  set rest := ConZonotope.step_rest (fun k => ConZonotope.step_ptBox (a k))
    (ConZonotope.step_ptBox b) R j with hrest_def
  -- the factor's share is at most the rest's upper end
  have hU : toReal (a j) * ξ j ≤ toReal (rest.sup 0) :=
    le_trans (by linarith) hrest.2
  have hq : ltStrict FloatOps.zero (a j) = true ∨ ltStrict (a j) FloatOps.zero = true →
      ConZonotope.aux_has ((ConZonotope.step_ptBox (rest.sup 0)).rdivide
        (ConZonotope.step_ptBox (a j))) (toReal (rest.sup 0) / toReal (a j)) := fun t =>
    ConZonotope.aux_div (ConZonotope.aux_pt _) (ConZonotope.aux_pt _) t
  simp only [ConZonotope.step_narrowLe, ← hrest_def]
  split
  · next t =>
    have hpos : 0 < toReal (a j) := by
      have := toReal_lt_of_ltStrict t
      rwa [toReal_zero] at this
    have h1 : ξ j ≤ toReal (rest.sup 0) / toReal (a j) := by
      rw [le_div_iff₀ hpos, mul_comm]; exact hU
    exact ConZonotope.aux_meet hR (hR j).1 (h1.trans (hq (Or.inl t)).2)
  -- a negative coefficient bounds from below
  split
  · next t =>
    have hneg : toReal (a j) < 0 := by
      have := toReal_lt_of_ltStrict t
      rwa [toReal_zero] at this
    have h1 : toReal (rest.sup 0) / toReal (a j) ≤ ξ j := by
      rw [div_le_iff_of_neg hneg, mul_comm]; exact hU
    exact ConZonotope.aux_meet hR ((hq (Or.inr t)).1.trans h1) (hR j).2
  · exact ⟨R, rfl, hR⟩

omit [ToRat 𝕋] in
/-- A fold of narrowings that each keep the vector keeps it. -/
private theorem ConZonotope.aux_foldlM {α : Type} {ξ : Vec ℝ h} (L : List α)
    (f : Vec 𝕋 h × Vec 𝕋 h → α → Option (Vec 𝕋 h × Vec 𝕋 h))
    (hf : ∀ a ∈ L, ∀ R, ConZonotope.aux_in ξ R → ∃ R', f R a = some R'
      ∧ ConZonotope.aux_in ξ R') : -- --- CONCL ---
    ∀ R, ConZonotope.aux_in ξ R → ∃ R', L.foldlM f R = some R'
      ∧ ConZonotope.aux_in ξ R' := by -- --- PROOF ---
  induction L with
  | nil => exact fun R hR => ⟨R, rfl, hR⟩
  | cons a L ih =>
    intro R hR
    obtain ⟨R₁, h₁, hR₁⟩ := hf a List.mem_cons_self R hR
    obtain ⟨R₂, h₂, hR₂⟩ := ih (fun b hb => hf b (List.mem_cons_of_mem _ hb)) R₁ hR₁
    exact ⟨R₂, by rw [List.foldlM_cons, h₁]; exact h₂, hR₂⟩

omit [ToRat 𝕋] in
/-- The ranges hold every feasible factor vector of the unit box. -/
private theorem ConZonotope.aux_bounds {P : HPolytope 𝕋 (Vec 𝕋 h)} (Y : List (Vec 𝕋 P.me))
    {ξ : Vec ℝ h} (hξ : ∀ j, |ξ j| ≤ 1) (hP : ξ ∈ P.nominal.toSet) : -- --- CONCL ---
    ∃ R, ConZonotope.step_bounds P Y = some R ∧ ConZonotope.aux_in ξ R := by -- --- PROOF ---
  obtain ⟨hA, hAe⟩ := HPolytope.mem_nominal_iff.mp hP
  have h0 : ConZonotope.aux_in ξ ((fun _ => neg one, fun _ => one) : Vec 𝕋 h × Vec 𝕋 h) := by
    intro k
    rw [toReal_neg, toReal_one]
    exact abs_le.mp (hξ k)
  -- the combined equality rows
  have heqs := ConZonotope.aux_foldlM (ξ := ξ) Y
    (fun R y => (List.finRange h).foldlM (ConZonotope.step_narrowEq
      (ConZonotope.step_combination P y).1 (ConZonotope.step_combination P y).2) R)
    (fun y _ R hR => by
      set a : Fin h → ℝ := fun k => ∑ r, toReal (y r) * toReal (P.Ae r k) with ha_def
      set b : ℝ := ∑ r, toReal (y r) * (toRealMat P.Ae *ᵥ ξ) r with hb_def
      have ha : ∀ k, ConZonotope.aux_has ((ConZonotope.step_combination P y).1 k) (a k) := by
        intro k
        have hs := ConZonotope.aux_foldl (List.finRange P.me) _
          (fun r => toReal (y r) * toReal (P.Ae r k)) _ 0 ConZonotope.aux_zero fun r _ =>
            ConZonotope.aux_times (ConZonotope.aux_pt (y r))
              (ConZonotope.aux_pt (P.Ae r k))
        rw [zero_add, ← Fin.sum_univ_def] at hs
        exact hs
      -- the right-hand side, each row of `Ae ξ` within its slack
      have hb : ConZonotope.aux_has (ConZonotope.step_combination P y).2 b := by
        have hrow : ∀ r : Fin P.me, ConZonotope.aux_has
            ⟨fun _ => subDown (P.be r) (absolute (P.be_error r)),
              fun _ => addUp (P.be r) (absolute (P.be_error r))⟩
            ((toRealMat P.Ae *ᵥ ξ) r) := by
          intro r
          have h1 := abs_le.mp (hAe r)
          have h2 := subDown_le_sub (P.be r) (absolute (P.be_error r))
          have h3 := add_le_addUp (P.be r) (absolute (P.be_error r))
          rw [toReal_absolute] at h2 h3
          exact ⟨show toReal (subDown (P.be r) (absolute (P.be_error r))) ≤ _ by linarith,
            show _ ≤ toReal (addUp (P.be r) (absolute (P.be_error r))) by linarith⟩
        -- summed with the multipliers
        have hs := ConZonotope.aux_foldl (List.finRange P.me) _
          (fun r => toReal (y r) * (toRealMat P.Ae *ᵥ ξ) r) _ 0 ConZonotope.aux_zero fun r _ =>
            ConZonotope.aux_times (ConZonotope.aux_pt (y r)) (hrow r)
        rw [zero_add, ← Fin.sum_univ_def] at hs
        exact hs
      -- the combination is an equality of the factor vector
      have heq : ∑ k, a k * ξ k = b := by
        simp only [ha_def, hb_def, Finset.sum_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => by
          rw [mul_assoc]; rfl
      exact ConZonotope.aux_foldlM (ξ := ξ) (List.finRange h) _
        (fun j _ R hR => ConZonotope.aux_narrowEq ha hb heq hR j) R hR) _ h0
  obtain ⟨R₁, h₁, hR₁⟩ := heqs
  -- the halfspace rows
  obtain ⟨R₂, h₂, hR₂⟩ := ConZonotope.aux_foldlM (ξ := ξ) (List.finRange P.m)
    (fun R i => (List.finRange h).foldlM
      (ConZonotope.step_narrowLe (P.A i) (addUp (P.b i) (absolute (P.b_error i)))) R)
    (fun i _ R hR => by
      have hle : ∑ k, toReal (P.A i k) * ξ k ≤ toReal (addUp (P.b i) (absolute (P.b_error i))) := by
        have h1 := add_le_addUp (P.b i) (absolute (P.b_error i))
        rw [toReal_absolute] at h1
        exact le_trans (hA i) h1
      exact ConZonotope.aux_foldlM (ξ := ξ) (List.finRange h) _
        (fun j _ R hR => ConZonotope.aux_narrowLe hle hR j) R hR) R₁ hR₁
  refine ⟨R₂, ?_, hR₂⟩
  unfold ConZonotope.step_bounds
  rw [h₁]
  exact h₂


-- =======================================  MAIN THEOREM  ======================================= --

omit [ToRat 𝕋] in
theorem ConZonotope.rescaleIterFloat_outer (cZ : ConZonotope 𝕋 (Vec 𝕋 n)) (eps : 𝕋)
    {x : Vec ℝ n} (hx : x ∈ cZ.toSet) : -- --- CONCL ---
    ∃ R, cZ.rescaleIterFloat eps = some R ∧ x ∈ R.toSet := by -- --- PROOF ---
  -- a point of the set has a feasible factor vector
  have hx' := hx
  obtain ⟨y, hy, e, he, hxe⟩ := hx'
  obtain ⟨ξ, hξ, hP, -⟩ := ConZonotope.mem_nominalSet_iff.mp hy
  obtain ⟨R, hR, -⟩ := ConZonotope.aux_bounds (ConZonotope.step_multipliers cZ.P eps) hξ hP
  refine ⟨cZ.rescale R.1 R.2, by rw [ConZonotope.rescaleIterFloat, hR, Option.map_some], ?_⟩
  refine ConZonotope.rescale_outer cZ R.1 R.2 (fun ζ hζ hζP j => ?_) hx
  obtain ⟨R', hR', hin⟩ := ConZonotope.aux_bounds (ConZonotope.step_multipliers cZ.P eps) hζ hζP
  cases hR.symm.trans hR'
  exact hin j

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
