module

public import CORALean.NN.Operations.CrownNetAffineForms
public import CORALean.NN.Definitions.CrownNetTraces
public import CORALean.NN.Theorems.Basic
public import CORALean.NN.Layers.Theorems.Basic

@[expose] public section

/-!
# The affine forms of a recorded chain are exact in their factors

At an input of the box, one point of the factors' box gives every crossing neuron's input and the
row on the outputs by their forms, and it holds each neuron's error: `relu z = s z + h + h ε`.

## Inputs
* `F` – the chain at its bounds
* `α` – the slopes per ReLU layer
* `x₀` – the box's center
* `r` – its radius
* `Λ` – the row on the outputs
* `x` – an input of the box
* `y` – its output

## Hypotheses
* `hx` – `x` lies in the box
* `h` – the exact chain maps `x` to `y`, every ReLU's input within its bounds

## Conclusion
* factors in `[-1, 1]` at which the row's form is its value at `y` and, for the neuron `j` of the
  list, the form of its input is a number within its bounds whose ReLU is its line plus the error of
  the factor `n + j`, below the number of factors
-/

-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n k : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- An entry of a vector built entry by entry. -/
private theorem CrownNet.aux_get_ofFn {α : Type} {m : ℕ} (f : Fin m → α) (j : Fin m) :
    (Vector.ofFn f).get j = f j := by
  rw [Vector.get]
  simp

/-- A neuron's exact error in units of its half offset: `relu z = s z + h + h ε`. -/
private noncomputable def CrownNet.aux_error (p : Bool) (s o : 𝕋) (z : ℝ) : ℝ :=
  (Real.reluUnless p z - toReal s * z) / (toReal o / 2) - 1

/-- On its bounds a ReLU is its line where it has no offset; else the offset is above zero and the
error lies in `[-1, 1]`. -/
private theorem CrownNet.aux_line (p : Bool) (a : Option 𝕋) (l u : 𝕋) {z : ℝ} (hl : toReal l ≤ z)
    (hu : z ≤ toReal u) : -- --- CONCL ---
    ((CrownNet.step_line p a l u).2 = none →
      Real.reluUnless p z = toReal (CrownNet.step_line p a l u).1 * z) ∧
    ∀ o, (CrownNet.step_line p a l u).2 = some o →
      0 < toReal o ∧
        |CrownNet.aux_error p (CrownNet.step_line p a l u).1 o z| ≤ 1 := by -- --- PROOF ---
  unfold CrownNet.step_line
  -- a neuron carried on is the line of slope one
  rcases p with _ | _
  swap
  · simp [Real.reluUnless, toReal_one]
  simp only [CrownNet.aux_error, Real.reluUnless, Bool.false_or, Bool.false_eq_true, if_false]
  by_cases h1 : le zero l = true
  · have h0 := toReal_le_of_le h1
    rw [toReal_zero] at h0
    simp [h1, toReal_one, Real.relu, h0.trans hl]
  by_cases h2 : le u zero = true
  · have h0 := toReal_le_of_le h2
    rw [toReal_zero] at h0
    simp [h1, h2, toReal_zero, Real.relu, hu.trans h0]
  simp only [h1, h2, Bool.false_eq_true, if_false]
  refine ⟨fun h => by simp at h, fun o ho => ?_⟩
  -- for any slope in `[0, 1]`
  suffices H : ∀ s : 𝕋, 0 ≤ toReal s → toReal s ≤ 1 →
      some (if ltStrict zero (maximum (neg (mulDown s l)) (subUp u (mulDown s u))) then
        maximum (neg (mulDown s l)) (subUp u (mulDown s u)) else
        addUp (absolute (maximum (neg (mulDown s l)) (subUp u (mulDown s u)))) one) = some o →
      0 < toReal o ∧ |(Real.relu z - toReal s * z) / (toReal o / 2) - 1| ≤ 1 from
    H _ (clampUnit_nonneg _) (clampUnit_le_one _) ho
  clear ho
  intro s hs0 hs1 ho
  obtain ⟨m, hm⟩ : ∃ m, m = maximum (neg (mulDown s l))
      (subUp u (mulDown s u)) := ⟨_, rfl⟩
  rw [← hm, Option.some.injEq] at ho
  -- the offset is above zero, and at least the line's loss at both ends
  have hmo : toReal m ≤ toReal o ∧ 0 < toReal o := by
    rw [← ho]
    split_ifs with h
    · exact ⟨le_rfl, by simpa [toReal_zero] using toReal_lt_of_ltStrict h⟩
    · have := add_le_addUp (absolute m) one
      rw [toReal_absolute, toReal_one] at this
      exact ⟨by linarith [le_abs_self (toReal m)], by linarith [abs_nonneg (toReal m)]⟩
  have hsl : -(toReal s * toReal l) ≤ toReal m := by
    rw [hm, toReal_maximum, toReal_neg]
    exact (neg_le_neg (mulDown_le_mul s l)).trans (le_max_left _ _)
  have hsu : toReal u - toReal s * toReal u ≤ toReal m := by
    rw [hm, toReal_maximum]
    exact ((sub_le_sub_left (mulDown_le_mul s u) _).trans (sub_le_subUp _ _)).trans
      (le_max_right _ _)
  refine ⟨hmo.2, ?_⟩
  -- the ReLU lies between the line and its offset
  have h0 : 0 ≤ Real.relu z - toReal s * z ∧ Real.relu z - toReal s * z ≤ toReal o := by
    rw [Real.relu]
    rcases le_total 0 z with hz | hz
    · rw [max_eq_left hz]
      constructor <;> nlinarith [hmo.1]
    · rw [max_eq_right hz]
      constructor <;> nlinarith [hmo.1]
  have hp : 0 < toReal o / 2 := by linarith [hmo.2]
  rw [abs_le]
  constructor
  · linarith [div_nonneg h0.1 hp.le]
  · rw [sub_le_iff_le_add, div_le_iff₀ hp]
    linarith

/-- The errors of the crossing neurons at the input `x`, layer by layer. -/
private noncomputable def CrownNet.aux_errors : {n k : ℕ} → CrownNet 𝕋 n k → List (Array 𝕋) →
    Vec ℝ n → List ℝ
  | _, _, .nil, _, _ => []
  | _, _, .linear W b rest, α, x =>
    rest.aux_errors α fun i => ∑ j, toReal (W i j) * x j + toReal (b i)
  | _, _, .split _ rest, α, x => rest.aux_errors α x
  | n, _, .act p l u _ _ _ _ rest, α, x =>
    ((List.finRange n).filterMap fun i =>
      let line := CrownNet.step_line (p i) (α.headD #[])[i.val]? (l i) (u i)
      line.2.map fun o => CrownNet.aux_error (p i) line.1 o (x i)) ++
      rest.aux_errors α.tail fun i => Real.reluUnless (p i) (x i)

/-- The neurons' part of a row: at coefficients `t` in their brackets and errors `ε`, the sum of
`|t| h + t h ε`. -/
private inductive CrownNet.aux_Errs : List (Bracket 𝕋 × 𝕋) → List ℝ → ℝ → Prop
  | nil : CrownNet.aux_Errs [] [] 0
  | cons {I : Bracket 𝕋} {h : 𝕋} {t ε w : ℝ} {l : List (Bracket 𝕋 × 𝕋)} {es : List ℝ}
      (ht : I.Holds t) (hh : 0 < toReal h) (hw : CrownNet.aux_Errs l es w) :
      CrownNet.aux_Errs ((I, h) :: l) (ε :: es) (|t| * toReal h + t * toReal h * ε + w)

/-- The parts of two rows' neurons add up. -/
private theorem CrownNet.aux_Errs.append {l l' : List (Bracket 𝕋 × 𝕋)} {es es' : List ℝ}
    {w w' : ℝ} (h : CrownNet.aux_Errs l es w)
    (h' : CrownNet.aux_Errs l' es' w') : -- --- CONCL ---
    CrownNet.aux_Errs (l ++ l') (es ++ es') (w + w') := by -- --- PROOF ---
  induction h with
  | nil => simpa using h'
  | cons ht hh _ ih =>
    rw [add_assoc]
    exact .cons ht hh ih

/-- The row at the values `z` and the errors `es` is `v`, for numbers within its brackets. -/
private def CrownNet.aux_RowHolds {n : ℕ} (ρ : AffineRow 𝕋 n) (z : Vec ℝ n) (es : List ℝ)
    (v : ℝ) : Prop :=
  ∃ (μ : Fin n → ℝ) (c w : ℝ), (∀ j, (ρ.row.get j).Holds (μ j)) ∧ ρ.const.Holds c ∧
    CrownNet.aux_Errs ρ.errs es w ∧ v = ∑ j, μ j * z j + c + w

/-- A row passed back through a map keeps its value. -/
private theorem CrownNet.aux_linear {n m : ℕ} (W : Mat 𝕋 m n) (b : Vec 𝕋 m) {ρ : AffineRow 𝕋 m}
    {z : Vec ℝ n} {es : List ℝ} {v : ℝ} (h : CrownNet.aux_RowHolds ρ
      (fun i => ∑ j, toReal (W i j) * z j + toReal (b i)) es v) : -- --- CONCL ---
    CrownNet.aux_RowHolds (ρ.step_linear W b) z es v := by -- --- PROOF ---
  obtain ⟨μ, c, w, hμ, hc, hw, rfl⟩ := h
  refine ⟨fun j => ∑ i, μ i * toReal (W i j), c + ∑ i, μ i * toReal (b i), w, fun j => ?_,
    hc.add (Bracket.holds_sum fun i => (hμ i).mul (Bracket.holds_point _)), hw, ?_⟩
  · simp only [AffineRow.step_linear, CrownNet.aux_get_ofFn]
    exact Bracket.holds_sum fun i => (hμ i).mul (Bracket.holds_point _)
  · simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
    ring

/-- A row passed back through ReLUs keeps its value, with the errors of the crossing ones. -/
private theorem CrownNet.aux_act {n : ℕ} (p : Fin n → Bool) (a : Array 𝕋) (l u : Vec 𝕋 n)
    {ρ : AffineRow 𝕋 n} {z : Vec ℝ n} (hz : ∀ i, toReal (l i) ≤ z i ∧ z i ≤ toReal (u i))
    {es : List ℝ} {v : ℝ}
    (h : CrownNet.aux_RowHolds ρ (fun i => Real.reluUnless (p i) (z i)) es v) : -- --- CONCL ---
    CrownNet.aux_RowHolds (ρ.step_act p a l u) z (((List.finRange n).filterMap fun i =>
      let line := CrownNet.step_line (p i) a[i.val]? (l i) (u i)
      line.2.map fun o => CrownNet.aux_error (p i) line.1 o (z i)) ++ es) v := by -- --- PROOF ---
  obtain ⟨μ, c, w, hμ, hc, hw, rfl⟩ := h
  let line (i : Fin n) := CrownNet.step_line (p i) a[i.val]? (l i) (u i)
  -- a neuron's part: none where it has no offset
  let t (i : Fin n) : ℝ := (line i).2.elim 0 fun o =>
    |μ i| * toReal (half o) + μ i * toReal (half o) * CrownNet.aux_error (p i) (line i).1 o (z i)
  have hpart : ∀ L : List (Fin n), CrownNet.aux_Errs
      (L.filterMap fun i => (line i).2.map fun o => (ρ.row.get i, half o))
      (L.filterMap fun i => (line i).2.map fun o => CrownNet.aux_error (p i) (line i).1 o (z i))
      (L.map t).sum := by
    intro L
    induction L with
    | nil => exact .nil
    | cons i L ih =>
      rw [List.map_cons, List.sum_cons]
      cases ho : (line i).2 with
      | none => simpa [ho, t] using ih
      | some o =>
        have hpos := ((CrownNet.aux_line (p i) a[i.val]? (l i) (u i) (hz i).1 (hz i).2).2 o ho).1
        simp only [List.filterMap_cons, ho, Option.map_some, t, Option.elim_some]
        exact .cons (hμ i) (by rw [toReal_half]; linarith) ih
  -- the row's slopes, its constant, and its neurons' parts
  refine ⟨fun i => μ i * toReal (line i).1,
    c + ∑ i, min (μ i) 0 * toReal ((line i).2.getD zero), ((List.finRange n).map t).sum + w,
    fun i => ?_, ?_, ?_, ?_⟩
  · simp only [AffineRow.step_act, CrownNet.aux_get_ofFn]
    exact (hμ i).mul (Bracket.holds_point _)
  · simp only [AffineRow.step_act, CrownNet.aux_get_ofFn]
    exact hc.add (Bracket.holds_sum fun i => (hμ i).negPart.mul (Bracket.holds_point _))
  · simp only [AffineRow.step_act, CrownNet.aux_get_ofFn]
    exact (hpart _).append hw
  · -- the ReLU is its line and the error, neuron by neuron
    have key : ∀ i, μ i * Real.reluUnless (p i) (z i) = μ i * toReal (line i).1 * z i +
        min (μ i) 0 * toReal ((line i).2.getD zero) + t i := by
      intro i
      obtain ⟨h1, h2⟩ := CrownNet.aux_line (p i) a[i.val]? (l i) (u i) (hz i).1 (hz i).2
      cases ho : (line i).2 with
      | none =>
        simp only [t, ho, Option.elim_none, Option.getD_none, toReal_zero, h1 ho, line]
        ring
      | some o =>
        -- across zero, by the definition of the error
        have hpos : toReal o ≠ 0 := (h2 o ho).1.ne'
        have hr : Real.reluUnless (p i) (z i) = toReal (line i).1 * z i + toReal o / 2 +
            toReal o / 2 * CrownNet.aux_error (p i) (line i).1 o (z i) := by
          rw [CrownNet.aux_error]
          field_simp
          ring
        simp only [t, ho, Option.elim_some, Option.getD_some, toReal_half]
        rw [hr]
        rcases le_total 0 (μ i) with hs | hs
        · rw [min_eq_right hs, abs_of_nonneg hs]; ring
        · rw [min_eq_left hs, abs_of_nonpos hs]; ring
    have hsum : ((List.finRange n).map t).sum = ∑ i, t i := by
      rw [← List.ofFn_eq_map, List.sum_ofFn]
    rw [hsum, Finset.sum_congr rfl fun i _ => key i, Finset.sum_add_distrib,
      Finset.sum_add_distrib]
    ring

/-- The neurons' part as a sum over more factors than it has: the coefficients behind it are zero,
and the errors may go on. -/
private theorem CrownNet.aux_Errs.sum {l : List (Bracket 𝕋 × 𝕋)} {es : List ℝ} {w : ℝ}
    (h : CrownNet.aux_Errs l es w) {total : List ℝ} (hp : es <+: total) {M : ℕ}
    (hM : total.length ≤ M) : -- --- CONCL ---
    ∃ T : ℕ → ℝ, (∀ g, match l[g]? with
        | some (c, h) => (c * Bracket.point h).Holds (T g)
        | none => T g = 0) ∧
      w = ∑ g : Fin M, (|T g| + T g * total.getD g 0) := by -- --- PROOF ---
  induction h generalizing total M with
  | nil => exact ⟨fun _ => 0, fun g => by simp, by simp⟩
  | @cons I h t ε w l es ht hh _ ih =>
    obtain ⟨rest, rfl⟩ := hp
    rw [List.cons_append, List.length_cons] at hM
    obtain ⟨M, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
    obtain ⟨T, hT, hw⟩ := ih (List.prefix_append es rest) (Nat.le_of_succ_le_succ hM)
    refine ⟨fun g => g.casesOn (t * toReal h) T, fun g => ?_, ?_⟩
    · cases g with
      | zero => exact ht.mul (Bracket.holds_point h)
      | succ g => simpa using hT g
    · rw [Fin.sum_univ_succ, hw]
      simp only [Fin.val_zero, Fin.val_succ, List.cons_append, List.getD_cons_zero,
        List.getD_cons_succ]
      change _ = |t * toReal h| + t * toReal h * ε + _
      rw [abs_mul, abs_of_pos hh]

/-- The factors: the box's, then the errors. -/
private def CrownNet.aux_factors {n : ℕ} (β : Vec ℝ n) (total : List ℝ) (g : ℕ) : ℝ :=
  if h : g < n then β ⟨g, h⟩ else total.getD (g - n) 0

/-- A row on the inputs is its form at the factors. -/
private theorem CrownNet.aux_close {n M : ℕ} (x₀ r : Vec 𝕋 n) {ρ : AffineRow 𝕋 n}
    {β : Vec ℝ n} (hr : ∀ j, 0 ≤ toReal (r j)) {es total : List ℝ} (hp : es <+: total)
    (hM : total.length ≤ M) {v : ℝ}
    (h : CrownNet.aux_RowHolds ρ (fun j => toReal (x₀ j) + toReal (r j) * β j)
      es v) : -- --- CONCL ---
    (ρ.step_close (n + M) x₀ r).Holds (CrownNet.aux_factors β total) v := by -- --- PROOF ---
  obtain ⟨μ, c, w, hμ, hc, hw, rfl⟩ := h
  obtain ⟨T, hT, rfl⟩ := hw.sum hp hM
  let A : Fin (n + M) → ℝ := fun g =>
    if h : g.val < n then μ ⟨g, h⟩ * toReal (r ⟨g, h⟩) else T (g.val - n)
  -- the coefficients within their brackets
  have hA : ∀ g, ((ρ.step_close (n + M) x₀ r).coef.get g).Holds (A g) := by
    intro g
    simp only [AffineRow.step_close, CrownNet.aux_get_ofFn, A]
    split_ifs with hg
    · exact (hμ _).mul (Bracket.holds_point _)
    · have := hT (g.val - n)
      rw [List.getElem?_toArray]
      cases hl : ρ.errs[g.val - n]? with
      | none =>
        rw [hl] at this
        simp only at this ⊢
        rw [this, ← toReal_zero (𝕋 := 𝕋)]
        exact Bracket.holds_point _
      | some p =>
        rw [hl] at this
        exact this
  refine ⟨A, (∑ j, μ j * toReal (x₀ j) - ∑ j, |μ j| * toReal (r j) + c) + ∑ g, |A g|, hA, ?_, ?_⟩
  · exact (((Bracket.holds_sum fun j => (hμ j).mul (Bracket.holds_point _)).sub
      (Bracket.holds_sum fun j => (hμ j).abs.mul (Bracket.holds_point _))).add hc).add
      (Bracket.holds_sum fun g => (hA g).abs)
  · -- the center's 1-norms cancel
    simp only [Fin.sum_univ_add, A, CrownNet.aux_factors, Fin.val_castAdd, Fin.is_lt, dif_pos,
      Fin.eta, Fin.val_natAdd, Nat.not_lt.mpr (Nat.le_add_right _ _), dif_neg, not_false_eq_true,
      Nat.add_sub_cancel_left, abs_mul, abs_of_nonneg (hr _), Finset.sum_add_distrib, mul_add]
    simp only [mul_assoc]
    ring

/-- As many errors as crossing neurons. -/
private theorem CrownNet.aux_length {n k : ℕ} (F : CrownNet 𝕋 n k) (α : List (Array 𝕋))
    (x : Vec ℝ n) : -- --- CONCL ---
    (F.aux_errors α x).length = F.step_count := by -- --- PROOF ---
  induction F generalizing α with
  | nil => rfl
  | linear W b rest ih => exact ih α _
  | split m rest ih => exact ih α _
  | @act n k p l u sl bl su bu rest ih =>
    rw [CrownNet.aux_errors, CrownNet.step_count, List.length_append, ih]
    congr 1
    induction List.finRange n with
    | nil => rfl
    | cons i L ih' =>
      rw [List.countP_cons, ← ih', List.filterMap_cons]
      unfold CrownNet.step_line
      cases hp : p i <;> simp only [Bool.true_or, Bool.false_or, if_true] <;> try simp
      by_cases h1 : le zero (l i) = true
      · simp [h1]
      · by_cases h2 : le (u i) zero = true <;> simp [h1, h2]

/-- What is known of a crossing neuron: its input is its form, within its bounds, and its ReLU is
its line with the error `ε`. -/
private def AffineNeuron.aux_Holds {N : ℕ} (ν : AffineNeuron 𝕋 N) (e : ℕ → ℝ) (ε : ℝ) : Prop :=
  ∃ z, ν.toAffineForm.Holds e z ∧ toReal ν.l ≤ z ∧ z ≤ toReal ν.u ∧ 0 < toReal ν.half ∧
    Real.relu z = toReal ν.slope * z + toReal ν.half + toReal ν.half * ε

/-- The forms of a chain's crossing neurons and of its output row, where `back` closes the rows on
its inputs. -/
private theorem CrownNet.aux_forms {N n k : ℕ} (F : CrownNet 𝕋 n k) (α : List (Array 𝕋))
    (back : AffineRow 𝕋 n → AffineForm 𝕋 N) (Λ : Vec 𝕋 k) (e : ℕ → ℝ) {x : Vec ℝ n}
    {y : Vec ℝ k} (h : F.Traces x y) (hback : ∀ ρ es v, es <+: F.aux_errors α x →
      CrownNet.aux_RowHolds ρ x es v → (back ρ).Holds e v) : -- --- CONCL ---
    (F.step_forms α back Λ).2.Holds e (∑ i, toReal (Λ i) * y i) ∧
      List.Forall₂ (AffineNeuron.aux_Holds · e) (F.step_forms α back Λ).1
        (F.aux_errors α x) := by -- --- PROOF ---
  induction F generalizing α with
  | nil =>
    refine ⟨hback _ [] _ List.nil_prefix ⟨fun i => toReal (Λ i), toReal (zero : 𝕋), 0, fun i => ?_,
      Bracket.holds_point _, .nil, ?_⟩, .nil⟩
    · rw [CrownNet.aux_get_ofFn]
      exact Bracket.holds_point _
    · rw [show y = x from h, toReal_zero, add_zero, add_zero]
  | linear W b rest ih =>
    exact ih α _ Λ h fun ρ es v hp hρ => hback _ es v hp (CrownNet.aux_linear W b hρ)
  | split m rest ih => exact ih α back Λ h hback
  | @act n k p l u sl bl su bu rest ih =>
    obtain ⟨hout, hrest⟩ := ih α.tail _ Λ h.2 fun ρ es v hp hρ => hback _ _ v
      ((List.prefix_append_right_inj _).mpr hp) (CrownNet.aux_act p (α.headD #[]) l u h.1 hρ)
    refine ⟨hout, List.rel_append ?_ hrest⟩
    -- a crossing neuron of this layer: its input is a unit row
    induction List.finRange n with
    | nil => exact .nil
    | cons i L ih' =>
      obtain ⟨-, h2⟩ := CrownNet.aux_line (p i) (α.headD #[])[i.val]? (l i) (u i) (h.1 i).1
        (h.1 i).2
      rw [List.filterMap_cons, List.filterMap_cons]
      cases ho : (CrownNet.step_line (p i) (α.headD #[])[i.val]? (l i) (u i)).2 with
      | none =>
        simp only [ho, Option.map_none]
        exact ih'
      | some o =>
        -- its row, its bounds, and its line with the error
        simp only [ho, Option.map_some]
        refine .cons ⟨x i, hback _ [] _ List.nil_prefix ⟨fun j => if j = i then 1 else 0,
          toReal (zero : 𝕋), 0, fun j => ?_, Bracket.holds_point _, .nil, ?_⟩,
          (h.1 i).1, (h.1 i).2, ?_, ?_⟩ ih'
        · rw [CrownNet.aux_get_ofFn]
          dsimp only
          split_ifs
          · exact ⟨toReal_one.le, toReal_one.ge⟩
          · exact ⟨toReal_zero.le, toReal_zero.ge⟩
        · simp [toReal_zero]
        · rw [toReal_half]; linarith [(h2 o ho).1]
        · -- a crossing neuron is not carried on
          have hp : p i = false := by
            cases h : p i
            · rfl
            · simp [CrownNet.step_line, h] at ho
          have hpos : toReal o ≠ 0 := (h2 o ho).1.ne'
          rw [CrownNet.aux_error, toReal_half, hp, Real.reluUnless,
            if_neg Bool.false_ne_true]
          field_simp
          ring

/-- Every error lies in `[-1, 1]`. -/
private theorem CrownNet.aux_errorsLe {n k : ℕ} (F : CrownNet 𝕋 n k) (α : List (Array 𝕋))
    {x : Vec ℝ n} {y : Vec ℝ k} (h : F.Traces x y) : -- --- CONCL ---
    ∀ ε ∈ F.aux_errors α x, |ε| ≤ 1 := by -- --- PROOF ---
  induction F generalizing α with
  | nil => intro ε hε; simp [CrownNet.aux_errors] at hε
  | linear W b rest ih => exact ih α h
  | split m rest ih => exact ih α h
  | act p l u sl bl su bu rest ih =>
    intro ε hε
    rcases List.mem_append.mp hε with hε | hε
    · obtain ⟨i, -, hi⟩ := List.mem_filterMap.mp hε
      obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp hi
      exact ((CrownNet.aux_line _ _ (l i) (u i) (h.1 i).1 (h.1 i).2).2 o ho).2
    · exact ih α.tail h.2 ε hε

/-- A point within `r` of `c` is `c + r s` for an `s` in `[-1, 1]`. -/
private theorem CrownNet.aux_scale {t c r : ℝ} (h : |t - c| ≤ r) : -- --- CONCL ---
    ∃ s : ℝ, |s| ≤ 1 ∧ t = c + r * s := by -- --- PROOF ---
  rcases eq_or_lt_of_le ((abs_nonneg _).trans h) with hr | hr
  · refine ⟨0, by simp, ?_⟩
    rw [← hr] at h
    linarith [abs_nonpos_iff.mp h]
  · refine ⟨(t - c) / r, ?_, ?_⟩
    · rw [abs_div, abs_of_pos hr, div_le_one hr]
      exact h
    · field_simp
      ring


-- =======================================  MAIN THEOREM  ======================================= --

theorem CrownNet.affineForms_hold (F : CrownNet 𝕋 n k) (α : List (Array 𝕋))
    (x₀ r : Vec 𝕋 n) (Λ : Vec 𝕋 k) {x : Vec ℝ n} {y : Vec ℝ k}
    (hx : ∀ j, |x j - toReal (x₀ j)| ≤ toReal (r j)) (h : F.Traces x y) : -- --- CONCL ---
    ∃ e : ℕ → ℝ, (∀ g, |e g| ≤ 1) ∧
      (F.affineForms α x₀ r Λ).2.2.Holds e (∑ i, toReal (Λ i) * y i) ∧
      ∀ j ν, (F.affineForms α x₀ r Λ).2.1[j]? = some ν →
        n + j < (F.affineForms α x₀ r Λ).1 ∧ ∃ z, ν.toAffineForm.Holds e z ∧
          toReal ν.l ≤ z ∧ z ≤ toReal ν.u ∧ 0 < toReal ν.half ∧
          Real.relu z = toReal ν.slope * z + toReal ν.half +
            toReal ν.half * e (n + j) := by -- --- PROOF ---
  choose β hβ hxβ using fun j => CrownNet.aux_scale (hx j)
  have hlen := F.aux_length α x
  obtain ⟨hout, hall⟩ := F.aux_forms α (AffineRow.step_close (n + F.step_count) x₀ r) Λ
    (CrownNet.aux_factors β (F.aux_errors α x)) h fun ρ es v hp hρ =>
      CrownNet.aux_close x₀ r (fun j => (abs_nonneg _).trans (hx j)) hp hlen.le
        (by rwa [← funext hxβ])
  refine ⟨_, fun g => ?_, hout, fun j ν hν => ?_⟩
  · -- the factors: the box's, an error, or zero
    unfold CrownNet.aux_factors
    split_ifs with hg
    · exact hβ _
    · rw [List.getD_eq_getElem?_getD]
      cases he : (F.aux_errors α x)[g - n]? with
      | none => simp
      | some ε => exact F.aux_errorsLe α h ε (List.mem_of_getElem? he)
  · obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hν
    have hj' : j < (F.aux_errors α x).length := hall.length_eq ▸ hj
    refine ⟨by rw [hlen] at hj'; exact Nat.add_lt_add_left hj' n, ?_⟩
    have := List.forall₂_iff_get.mp hall |>.2 j hj hj'
    have he : CrownNet.aux_factors β (F.aux_errors α x) (n + j) = (F.aux_errors α x)[j] := by
      simp [CrownNet.aux_factors, List.getD_eq_getElem?_getD, hj']
    rw [he]
    exact this

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
