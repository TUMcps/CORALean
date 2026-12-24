module

public import CORALean.NN.Operations.CrownRowThroughSoftmax
public import CORALean.NN.Theorems.CrownNetActLayerLeast
public import CORALean.NN.Theorems.CrownNetLinearLeast
public import CORALean.NN.Layers.Theorems.SoftmaxUpperLineHolds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# A row through a softmax layer is a lower bound

The rest of the row through the three layers (`CrownNet.actLayer_least`, `CrownNet.linear_least`),
and what the upper lines take (`softmaxUpperLine_holds`): a row entry below zero times the output
is at least that entry times its line.

## Inputs
* `S` – the layer
* `ρ` – the row on the outputs
* `x` – the inputs

## Hypotheses
* `hw₁` – the first margin is not negative
* `hw₂` – the second margin is not negative
* `hρ` – the row's gap is not negative
* `hx` – the inputs lie in their bounds
* `hz` – the sums lie in theirs
* `hR` – the lines of the exponentials hold
* `hR'` – those of the reciprocals

## Conclusion
* the gap is not negative, and the row on the inputs lies below the one on the outputs
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The bound of the arguments of `expUp k` is at most `2 ^ k / 2`: every doubling rounds down. -/
private theorem CrownRow.aux_argBound (k : ℕ) : -- --- CONCL ---
    toReal (expArgBound k : 𝕋) ≤ 2 ^ k / 2 := by -- --- PROOF ---
  unfold expArgBound
  split_ifs with h
  · rw [toReal_zero]; positivity
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
    rw [Nat.succ_sub_one, pow_succ, mul_div_assoc, div_self two_ne_zero, mul_one]
    have : ∀ k : ℕ, toReal ((fun x : 𝕋 => addDown x x)^[k] one) ≤ 2 ^ k := fun k => by
      induction k with
      | zero => simp [toReal_one]
      | succ k ih =>
        rw [Function.iterate_succ_apply', pow_succ]
        linarith [addDown_le_add ((fun x : 𝕋 => addDown x x)^[k] one)
          ((fun x : 𝕋 => addDown x x)^[k] one)]
    exact this k

/-- The upper lines of all outputs have the exponentials at the middle of the arguments. -/
private theorem SoftmaxLayer.aux_exps (S : SoftmaxLayer 𝕋 n m) {i j : Fin m}
    {L L' : 𝕋 × 𝕋 × Vec 𝕋 n} (h : L ∈ S.line i) (h' : L' ∈ S.line j) : -- --- CONCL ---
    L.2.2 = L'.2.2 := by -- --- PROOF ---
  have key : ∀ i L, S.line i = some L → L.2.2 = fun t => expDown S.k (half (addDown
      (if S.p t then zero else S.l t) (if S.p t then zero else S.u t))) := by
    intro i L h
    unfold SoftmaxLayer.line at h
    split_ifs at h with h0
    obtain ⟨h, -⟩ := Option.filter_eq_some_iff.mp h
    unfold softmaxUpperLine at h
    dsimp only at h
    split_ifs at h
    obtain rfl := Option.some.inj h
    rfl
  -- both are the exponentials at the middle
  rw [key i L h, key j L' h']

/-- The upper line of an output holds at the layer's exact values, where the carried entries, which
have no share, stand at zero, and its slopes are not negative. -/
private theorem SoftmaxLayer.aux_holds (S : SoftmaxLayer 𝕋 n m) (hw₁ : 0 ≤ toReal S.w₁)
    (hw₂ : 0 ≤ toReal S.w₂) {x : Vec ℝ n} (hx : ∀ i, toReal (S.l i) ≤ x i ∧ x i ≤ toReal (S.u i))
    (hz : ∀ i,
      let z := ∑ j, toReal (S.W i j) * CrownChain.mapUnless S.p Real.exp x j + toReal (S.b i)
      toReal (S.l' i) ≤ z ∧ z ≤ toReal (S.u' i)) {i : Fin m} {L : 𝕋 × 𝕋 × Vec 𝕋 n}
    (h : L ∈ S.line i) : -- --- CONCL ---
    0 ≤ toReal L.2.1 ∧ (∀ t, 0 ≤ toReal (L.2.2 t)) ∧ (∀ t, 0 ≤ toReal (S.W i t)) ∧
      S.apply x i ≤ toReal L.1 - ∑ t, toReal L.2.1 * toReal (S.W i t) * toReal (L.2.2 t) *
        x t := by -- --- PROOF ---
  rw [Option.mem_def, SoftmaxLayer.line] at h
  split_ifs at h with h0
  obtain ⟨h, hpos⟩ := Option.filter_eq_some_iff.mp h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_finRange,
    true_implies] at h0 hpos
  obtain ⟨⟨hp', hb⟩, hrow⟩ := h0
  have hb0 := toReal_le_of_le hb
  rw [toReal_zero] at hb0
  -- the row: zero at a carried entry, not negative, the arguments in the range of `exp`
  have hW0 : ∀ t, S.p t = true → toReal (S.W i t) = 0 := fun t ht => by
    have := hrow t
    rw [if_pos ht, Bool.and_eq_true] at this
    have h1 := toReal_le_of_le this.1
    have h2 := toReal_le_of_le this.2
    rw [toReal_zero] at h1 h2
    exact le_antisymm h1 h2
  have hW : ∀ t, 0 ≤ toReal (S.W i t) := fun t => by
    cases ht : S.p t
    · have := hrow t
      rw [if_neg (by simp [ht]), Bool.and_eq_true] at this
      simpa [toReal_zero] using toReal_le_of_le this.1
    · exact (hW0 t ht).ge
  -- the arguments, zero at a carried entry
  set y : Vec ℝ n := fun t => if S.p t then 0 else x t with hy
  have hsum : ∑ t, toReal (S.W i t) * Real.exp (y t) =
      ∑ t, toReal (S.W i t) * CrownChain.mapUnless S.p Real.exp x t :=
    Finset.sum_congr rfl fun t _ => by
      cases ht : S.p t
      · simp [hy, CrownChain.mapUnless, ht]
      · rw [hW0 t ht, zero_mul, zero_mul]
  have hlin : ∑ t, toReal L.2.1 * toReal (S.W i t) * toReal (L.2.2 t) * y t =
      ∑ t, toReal L.2.1 * toReal (S.W i t) * toReal (L.2.2 t) * x t :=
    Finset.sum_congr rfl fun t _ => by
      cases ht : S.p t
      · simp [hy, ht]
      · rw [hW0 t ht]; ring
  have hl := (hz i).1
  have hu := (hz i).2
  simp only [← hsum] at hl hu
  -- the line at the arguments
  have key := (softmaxUpperLine_holds S.k S.d hw₁ hw₂ hW hb0 (d := y) (fun t => by
      simp only [hy]; split_ifs
      · rw [toReal_zero]
      · exact (hx t).1) (fun t => by
      simp only [hy]; split_ifs
      · rw [toReal_zero]
      · exact (hx t).2) (fun t => by
      split_ifs with ht
      · rw [toReal_zero]; positivity
      · have := hrow t
        rw [if_neg ht, Bool.and_eq_true] at this
        exact (toReal_le_of_le this.2).trans (CrownRow.aux_argBound _)) hl hu L h).1
  refine ⟨by simpa [toReal_zero] using toReal_le_of_le hpos.1,
    fun t => by simpa [toReal_zero] using toReal_le_of_le (hpos.2 t), hW, ?_⟩
  simp only [hlin, hsum] at key
  simpa [SoftmaxLayer.apply, CrownChain.mapUnless, hp'] using key

/-- A row rounded down within its gap moves the row at `x` by at most the gap at `|x|`. -/
private theorem CrownRow.aux_row_le {T μ e x : ℝ} (hlo : μ ≤ T) (he : T - μ ≤ e) :
    μ * x - e * |x| ≤ T * x := by
  have h1 : 0 ≤ (e - (T - μ)) * |x| := mul_nonneg (by linarith) (abs_nonneg x)
  have h2 : 0 ≤ (T - μ) * (x + |x|) := mul_nonneg (by linarith) (by linarith [neg_abs_le x])
  nlinarith


-- =======================================  MAIN THEOREM  ======================================= --

theorem CrownRow.throughSoftmax_least (S : SoftmaxLayer 𝕋 n m) (hw₁ : 0 ≤ toReal S.w₁)
    (hw₂ : 0 ≤ toReal S.w₂) (ρ : CrownRow 𝕋 m) (hρ : ∀ j, 0 ≤ toReal (ρ.gap j)) {x : Vec ℝ n}
    (hx : ∀ i, toReal (S.l i) ≤ x i ∧ x i ≤ toReal (S.u i))
    (hz : ∀ i,
      let z := ∑ j, toReal (S.W i j) * CrownChain.mapUnless S.p Real.exp x j + toReal (S.b i)
      toReal (S.l' i) ≤ z ∧ z ≤ toReal (S.u' i))
    (hR : CrownChain.LinesHold S.p (some S.R) Real.exp S.l S.u)
    (hR' : CrownChain.LinesHold S.p' (some S.R') (fun t => 1 / max t 1) S.l'
      S.u') : -- --- CONCL ---
    (∀ j, 0 ≤ toReal ((ρ.throughSoftmax S).gap j)) ∧
      (ρ.throughSoftmax S).least x ≤ ρ.least (S.apply x) := by -- --- PROOF ---
  have get : ∀ {N : ℕ} {β : Type} (f : Fin N → β) (k : Fin N), (Vector.ofFn f).get k = f k :=
    fun f k => by rw [Vector.get]; simp
  set y := S.apply x with hy
  -- the parts of the row
  set tk : Vec 𝕋 m := fun i => ((SoftmaxLayer.step_taken S ρ.row).get i).1 with htk
  set rs : Vec 𝕋 m := fun i => ((SoftmaxLayer.step_taken S ρ.row).get i).2.1 with hrs
  set of : Vec 𝕋 m := fun i => ((SoftmaxLayer.step_taken S ρ.row).get i).2.2.1 with hof
  set κ := addDown ρ.const (dotDown tk of) with hκ
  have h4 : ∀ i, ((SoftmaxLayer.step_taken S ρ.row).get i).2.2.2 = S.line i := fun i => by
    simp only [SoftmaxLayer.step_taken, get]
    cases S.line i <;> rfl
  -- the exponentials of all lines
  set e : Vec 𝕋 n := ((List.finRange m).findSome? fun i =>
    ((SoftmaxLayer.step_taken S ρ.row).get i).2.2.2.map (·.2.2)).getD fun _ => zero with he
  have heq : ∀ i L, S.line i = some L → L.2.2 = e := by
    intro i L hL
    simp only [he, h4]
    cases hf : (List.finRange m).findSome? fun i => (S.line i).map (·.2.2) with
    | none =>
      have := List.findSome?_eq_none_iff.mp hf i (List.mem_finRange i)
      simp [hL] at this
    | some E =>
      obtain ⟨j, -, hj⟩ := List.exists_of_findSome?_eq_some hf
      obtain ⟨L', hL', rfl⟩ := Option.map_eq_some_iff.mp hj
      exact S.aux_exps hL hL'
  -- the rest through the three layers
  obtain ⟨g₁, b₁⟩ := CrownNet.actLayer_least S.p' (some S.R') S.l' S.u' #[] hR'
    ⟨rs, ρ.gap, κ, ρ.slack⟩ hρ hz
  obtain ⟨g₂, b₂⟩ := CrownNet.linear_least S.W S.b _ g₁ (CrownChain.mapUnless S.p Real.exp x)
  obtain ⟨g₃, b₃⟩ := CrownNet.actLayer_least S.p (some S.R) S.l S.u #[] hR _ g₂ hx
  set ρ₃ := (CrownNet.actLayer S.p (some S.R) S.l S.u #[]).backwardRow
    ((CrownNet.linear S.W S.b .nil).backwardRow
      ((CrownNet.actLayer S.p' (some S.R') S.l' S.u' #[]).backwardRow
        ⟨rs, ρ.gap, κ, ρ.slack⟩)) with hρ₃
  have hrest : ρ₃.least x ≤ (⟨rs, ρ.gap, κ, ρ.slack⟩ : CrownRow 𝕋 m).least y :=
    (b₃.trans b₂).trans b₁
  -- the slopes of the lines, exact
  set v : Vec ℝ m := fun i => match S.line i with
    | some L => -toReal (tk i) * toReal L.2.1
    | none => 0 with hv
  set T : Vec ℝ n := fun t => (∑ i, v i * toReal (S.W i t)) * toReal (e t) with hT
  have hline := fun i L (h : S.line i = some L) => S.aux_holds hw₁ hw₂ hx hz h
  have htk0 : ∀ i, toReal (tk i) ≤ 0 := fun i => by
    simp only [htk, SoftmaxLayer.step_taken, get]
    cases S.line i <;> simp [toReal_minimum, toReal_zero]
  have he0 : ∀ t, 0 ≤ toReal (e t) := fun t => by
    simp only [he, h4]
    cases hf : (List.finRange m).findSome? fun i => (S.line i).map (·.2.2) with
    | none => simp [toReal_zero]
    | some E =>
      obtain ⟨j, -, hj⟩ := List.exists_of_findSome?_eq_some hf
      obtain ⟨L', hL', rfl⟩ := Option.map_eq_some_iff.mp hj
      exact (hline j L' hL').2.1 t
  -- stored, rounded down and up
  set vD : Vec 𝕋 m := fun i => match S.line i with
    | some L => mulDown (neg (tk i)) L.2.1
    | none => zero with hvD
  set vU : Vec 𝕋 m := fun i => match S.line i with
    | some L => mulUp (neg (tk i)) L.2.1
    | none => zero with hvU
  set lo : Vec 𝕋 n := fun t => mulDown (dotDown vD fun i => S.W i t) (e t) with hlo
  set up : Vec 𝕋 n := fun t => mulUp (dotUp vU fun i => S.W i t) (e t) with hup
  -- every factor is not negative, so the products keep the side of the rounding
  have hloT : ∀ t, toReal (lo t) ≤ T t := fun t => by
    refine (mulDown_le_mul _ _).trans (mul_le_mul_of_nonneg_right ((dotDown_le _ _).trans
      (Finset.sum_le_sum fun i _ => ?_)) (he0 t))
    simp only [hvD, hv]
    cases h : S.line i with
    | none => simp [toReal_zero]
    | some L =>
      have := mulDown_le_mul (neg (tk i)) L.2.1
      rw [toReal_neg] at this
      exact mul_le_mul_of_nonneg_right this ((hline i L h).2.2.1 t)
  -- above
  have hTup : ∀ t, T t ≤ toReal (up t) := fun t => by
    refine (mul_le_mul_of_nonneg_right ((Finset.sum_le_sum fun i _ => ?_).trans
      (le_dotUp _ _)) (he0 t)).trans (mul_le_mulUp _ _)
    simp only [hvU, hv]
    cases h : S.line i with
    | none => simp [toReal_zero]
    | some L =>
      have := mul_le_mulUp (neg (tk i)) L.2.1
      rw [toReal_neg] at this
      exact mul_le_mul_of_nonneg_right this ((hline i L h).2.2.1 t)
  -- the result
  have hres : ρ.throughSoftmax S = ⟨fun t => (Vector.ofFn fun t => addDown (ρ₃.row t) (lo t)).get t,
      fun t => (Vector.ofFn fun t => addUp (ρ₃.gap t) (subUp (addUp (ρ₃.row t) (up t))
        (addDown (ρ₃.row t) (lo t)))).get t, ρ₃.const, ρ₃.slack⟩ := by
    unfold CrownRow.throughSoftmax
    have getf : ∀ {N : ℕ} (f : Fin N → 𝕋), (Vector.ofFn f).get = f := fun f => funext (get f)
    simp only [getf, h4, hlo, hup, hvD, hvU, he, hρ₃, hκ, hrs, htk, hof]
    rfl
  rw [hres]
  -- the stored row is below the exact one, by at most its new gap
  have hgap : ∀ t, toReal (ρ₃.row t) + T t - toReal (addDown (ρ₃.row t) (lo t)) ≤
      toReal (subUp (addUp (ρ₃.row t) (up t)) (addDown (ρ₃.row t) (lo t))) := fun t => by
    linarith [sub_le_subUp (addUp (ρ₃.row t) (up t)) (addDown (ρ₃.row t) (lo t)),
      add_le_addUp (ρ₃.row t) (up t), hTup t]
  have hrow : ∀ t, toReal (addDown (ρ₃.row t) (lo t)) ≤ toReal (ρ₃.row t) + T t := fun t => by
    linarith [addDown_le_add (ρ₃.row t) (lo t), hloT t]
  have hadd := fun t => add_le_addUp (ρ₃.gap t) (subUp (addUp (ρ₃.row t) (up t))
    (addDown (ρ₃.row t) (lo t)))
  simp only [get]
  refine ⟨fun t => by linarith [hadd t, g₃ t, hgap t, hrow t], ?_⟩
  -- the row with the slopes
  have s1 : ∑ t, toReal (addDown (ρ₃.row t) (lo t)) * x t - ∑ t, toReal (addUp (ρ₃.gap t)
      (subUp (addUp (ρ₃.row t) (up t)) (addDown (ρ₃.row t) (lo t)))) * |x t| ≤
      ∑ t, toReal (ρ₃.row t) * x t + ∑ t, T t * x t - ∑ t, toReal (ρ₃.gap t) * |x t| := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    have h1 := CrownRow.aux_row_le (x := x t) (hrow t) (hgap t)
    have h2 := mul_le_mul_of_nonneg_right (hadd t) (abs_nonneg (x t))
    nlinarith
  -- the lines at the output
  have s2 : ∑ i, toReal (tk i) * toReal (of i) + ∑ t, T t * x t ≤ ∑ i, toReal (tk i) * y i := by
    have hsw : ∑ t, T t * x t = ∑ i, v i * ∑ t, toReal (S.W i t) * toReal (e t) * x t := by
      simp only [hT, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => by ring
    rw [hsw, ← Finset.sum_add_distrib]
    -- output by output; without a line nothing is taken
    refine Finset.sum_le_sum fun i _ => ?_
    have h0 := htk0 i
    simp only [hv]
    cases h : S.line i with
    | none => simp [htk, hof, SoftmaxLayer.step_taken, get, h, toReal_zero]
    | some L =>
      have hof' : of i = L.1 := by simp [hof, SoftmaxLayer.step_taken, get, h]
      have := (hline i L h).2.2.2
      rw [heq i L h] at this
      have h3 : ∑ t, toReal L.2.1 * toReal (S.W i t) * toReal (e t) * x t =
          toReal L.2.1 * ∑ t, toReal (S.W i t) * toReal (e t) * x t := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
      rw [h3] at this
      rw [hof']
      have := mul_le_mul_of_nonpos_left this h0
      rw [hy]
      dsimp only
      linarith
  -- the row is what is taken and the rest
  have s3 : ∑ i, toReal (tk i) * y i + ∑ i, toReal (rs i) * y i = ∑ i, toReal (ρ.row i) * y i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [htk, hrs, SoftmaxLayer.step_taken, get]
    cases S.line i with
    | none => simp [toReal_zero]
    | some L =>
      simp only [toReal_minimum, toReal_maximum, toReal_zero]
      rw [← add_mul, min_add_max, add_zero]
  have s4 := addDown_le_add ρ.const (dotDown tk of)
  have s5 := dotDown_le tk of
  unfold CrownRow.least at hrest ⊢
  linarith

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
