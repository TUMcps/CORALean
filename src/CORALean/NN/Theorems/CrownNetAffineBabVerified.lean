module

public import CORALean.NN.Operations.CrownNetAffineBab
public import CORALean.NN.Theorems.CrownNetAffineFormsHold

@[expose] public section

/-!
# The branch and bound on the affine forms: verified holds

Where `CrownNet.affineBab` answers `true`, the row exceeds the margin at every input of the box. The
inputs of a node satisfy its sides, so by weak duality the least value of the Lagrangian on the
factors' box is below the row there, whatever the multipliers, and one child of a node holds an
input of it. No hypothesis on the slopes, the order of the splits or the options is needed.

## Inputs
* `F` – the chain at its bounds
* `α` – the slopes per ReLU layer
* `Λ` – the row on the outputs
* `b` – its offset
* `x₀` – the box's center
* `r` – its radius
* `margin` – the margin
* `o` – the options of the search
* `guide` – where the multipliers come from
* `x` – an input of the box
* `y` – its output

## Hypotheses
* `hv` – the search ends verified
* `hx` – `x` lies in the box
* `h` – the exact chain maps `x` to `y`, every ReLU's input within its bounds

## Conclusion
* the row less its offset exceeds the margin at `y`
-/

-- Authors:       Claude Opus 5.6, Claude Sonnet 5.6
-- Written:       21-December-2026
-- Last update:   24-December-2026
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

/-- At the factors `e` the split's neuron is on the side, within its bound there, and its own factor
in the row `D` is its form with the side's coefficient and shift. -/
private def AffineSide.aux_Holds {N : ℕ} (D : Fin N → ℝ) (e : ℕ → ℝ) (S : AffineSide 𝕋 N) : Prop :=
  ∃ (A : Fin N → ℝ) (a ρ σ : ℝ), (∀ g, (S.split.coef.get g).Holds (A g)) ∧
    S.split.center.Holds a ∧ (S.split.ratio S.off).Holds ρ ∧ (S.split.shift S.off).Holds σ ∧
    (if S.off then a + ∑ g, A g * e g ≤ 0 ∧ toReal S.split.l ≤ a + ∑ g, A g * e g else
      0 ≤ a + ∑ g, A g * e g ∧ a + ∑ g, A g * e g ≤ toReal S.split.u) ∧
    ∃ h : S.split.own < N, D ⟨S.split.own, h⟩ * e S.split.own = σ + ρ * ∑ g, A g * e g

/-- A node whose splits hold at the factors `e`, no neuron twice, with its rows. -/
private def CrownNet.aux_Good {N : ℕ} (D : Fin N → ℝ) (e : ℕ → ℝ)
    (rows : Array (Bracket 𝕋 × Bracket 𝕋 × Bracket 𝕋)) (S : Array (AffineSide 𝕋 N)) : Prop :=
  (∀ j (h : j < S.size), rows[j]? = some S[j].step_rows ∧ S[j].aux_Holds D e) ∧
    ∀ i j (hi : i < S.size) (hj : j < S.size), S[i].split.own = S[j].split.own → i = j

/-- The rows of a split hold at its form. -/
private theorem AffineSide.aux_rows {N : ℕ} (S : AffineSide 𝕋 N) {A : Fin N → ℝ} {a : ℝ}
    (hA : ∀ g, (S.split.coef.get g).Holds (A g)) (ha : S.split.center.Holds a) : -- --- CONCL ---
    S.step_rows.1.Holds (if S.off then a else -a) ∧
      S.step_rows.2.1.Holds (if S.off then toReal S.split.l - a else a - toReal S.split.u) ∧
      S.step_rows.2.2.Holds (∑ g, |A g|) := by -- --- PROOF ---
  refine ⟨?_, ?_, Bracket.holds_sum fun g => (hA g).abs⟩
  · dsimp only [AffineSide.step_rows]
    split_ifs
    · exact ha
    · exact ha.neg
  · dsimp only [AffineSide.step_rows]
    split_ifs
    · exact (Bracket.holds_point _).sub ha
    · exact ha.sub (Bracket.holds_point _)

/-- A form without its center is at most its 1-norm on the factors' box. -/
private theorem CrownNet.aux_norm {N : ℕ} (A : Fin N → ℝ) {e : ℕ → ℝ} (he : ∀ g, |e g| ≤ 1) :
    |∑ g, A g * e g| ≤ ∑ g, |A g| :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g _ => by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (he g))

/-- Weak duality at the factors `e`: the split factors `f j` of the row `D` replaced by their forms,
and the constraints' part `v` of the Lagrangian, whose coefficients are `m`. -/
private theorem CrownNet.aux_duality {N s : ℕ} (D : Fin N → ℝ) {e : ℕ → ℝ}
    (he : ∀ g, |e g| ≤ 1) (A : Fin s → Fin N → ℝ) (ρ σ m v : Fin s → ℝ) {f : Fin s → Fin N}
    (hf : Function.Injective f) {own : Fin N → Bool} (hown : ∀ g, own g = true ↔ ∃ j, f j = g)
    (hsub : ∀ j, D (f j) * e (f j) = σ j + ρ j * ∑ g, A j g * e g)
    (hcons : ∀ j, v j ≤ -(m j * ∑ g, A j g * e g)) : -- --- CONCL ---
    ∑ j, σ j + ∑ j, v j -
      ∑ g, |((if own g then 0 else D g) + ∑ j, ρ j * A j g) + ∑ j, m j * A j g| ≤
        ∑ g, D g * e g := by -- --- PROOF ---
  -- the split factors, each once
  have h1 : ∑ j, (σ j + ρ j * ∑ g, A j g * e g) = ∑ g, if own g then D g * e g else 0 := by
    have hset : Finset.univ.filter (fun g => own g = true) = Finset.univ.image f := by
      ext g
      simp [hown]
    rw [← Finset.sum_filter, hset, Finset.sum_image fun i _ j _ h => hf h]
    exact Finset.sum_congr rfl fun j _ => (hsub j).symm
  have hsplit : ∑ g, D g * e g = ∑ g, (if own g then 0 else D g) * e g +
      (∑ j, σ j + ∑ j, ρ j * ∑ g, A j g * e g) := by
    rw [← Finset.sum_add_distrib, h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    split_ifs <;> simp
  -- the coefficients at the factors
  have hr : ∑ g, (((if own g then 0 else D g) + ∑ j, ρ j * A j g) + ∑ j, m j * A j g) * e g =
      ∑ g, (if own g then 0 else D g) * e g + ∑ j, ρ j * ∑ g, A j g * e g +
        ∑ j, m j * ∑ g, A j g * e g := by
    simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm (f := fun g j => ρ j * (A j g * e g)),
      Finset.sum_comm (f := fun g j => m j * (A j g * e g))]
  have hdual := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hcons j
  rw [Finset.sum_neg_distrib] at hdual
  have hnorm := (abs_le.mp (CrownNet.aux_norm
    (fun g => ((if own g then 0 else D g) + ∑ j, ρ j * A j g) + ∑ j, m j * A j g) he)).1
  rw [hsplit]
  linarith

/-- The value of a node is at most the Lagrangian's in exact arithmetic, for numbers within the
brackets of its splits. -/
private theorem CrownNet.aux_lagrangian {N : ℕ} (o : AffineOptions 𝕋) {d : Vector (Bracket 𝕋) N}
    {c₀ : Bracket 𝕋} {D : Fin N → ℝ} {c : ℝ} (hD : ∀ g, (d.get g).Holds (D g)) (hc : c₀.Holds c)
    {rows : Array (Bracket 𝕋 × Bracket 𝕋 × Bracket 𝕋)} {S : Array (AffineSide 𝕋 N)}
    (hrow : ∀ j : Fin S.size, rows[j.val]?.getD S[j].step_rows = S[j].step_rows)
    {A : Fin S.size → Fin N → ℝ} {ρ σ b₀ b₁ : Fin S.size → ℝ}
    (hA : ∀ (j : Fin S.size) g, (S[j].split.coef.get g).Holds (A j g))
    (hρ : ∀ j : Fin S.size, (S[j].split.ratio S[j].off).Holds (ρ j))
    (hσ : ∀ j : Fin S.size, (S[j].split.shift S[j].off).Holds (σ j))
    (h₀ : ∀ j : Fin S.size, S[j].step_rows.1.Holds (b₀ j))
    (h₁ : ∀ j : Fin S.size, S[j].step_rows.2.1.Holds (b₁ j)) : -- --- CONCL ---
    let P (j : Fin S.size) : ℝ := toReal (maximum S[j].p zero)
    let Q (j : Fin S.size) : ℝ := toReal (maximum S[j].q zero)
    toReal (CrownNet.step_value o d c₀ S rows).1 ≤ (∑ j, σ j + c) +
      ∑ j, (P j * b₀ j + Q j * b₁ j) - ∑ g : Fin N,
        |((if S.any (·.split.own = g.val) then 0 else D g) + ∑ j, ρ j * A j g) +
          ∑ j, (if S[j].off then P j - Q j else -(P j - Q j)) * A j g| := by -- --- PROOF ---
  intro P Q
  -- the allowance for the rounding only lowers it
  refine (subDown_le_sub _ _).trans ((sub_le_self _ (by
    rw [toReal_maximum, toReal_zero]; exact le_max_right _ _)).trans ?_)
  refine (Bracket.Holds.sub ((((Bracket.holds_sum fun j => hσ j).add hc)).add
    (Bracket.holds_sum fun j => ?_)) (Bracket.holds_sum fun g => Bracket.Holds.abs ?_)).1
  · dsimp only
    rw [hrow j]
    exact ((Bracket.holds_point _).mul (h₀ j)).add ((Bracket.holds_point _).mul (h₁ j))
  · rw [CrownNet.aux_get_ofFn]
    refine Bracket.Holds.add (Bracket.Holds.add ?_
      (Bracket.holds_sum fun j => (hρ j).mul (hA j g)))
      (Bracket.holds_sum fun j => Bracket.Holds.mul ?_ (hA j g))
    · split_ifs
      · exact ⟨toReal_zero.le, toReal_zero.ge⟩
      · exact hD g
    · rw [CrownNet.aux_get_ofFn]
      split_ifs
      · exact (Bracket.holds_point _).sub (Bracket.holds_point _)
      · exact ((Bracket.holds_point _).sub (Bracket.holds_point _)).neg

/-- The constraints of a side at an input of it: their part of the Lagrangian is below what the
multipliers add to the coefficients. -/
private theorem AffineSide.aux_constraint {N : ℕ} (S : AffineSide 𝕋 N) {a w : ℝ}
    (h : if S.off then a + w ≤ 0 ∧ toReal S.split.l ≤ a + w else
      0 ≤ a + w ∧ a + w ≤ toReal S.split.u) : -- --- CONCL ---
    toReal (maximum S.p zero) * (if S.off then a else -a) + toReal (maximum S.q zero) *
      (if S.off then toReal S.split.l - a else a - toReal S.split.u) ≤
      -((if S.off then toReal (maximum S.p zero) - toReal (maximum S.q zero) else
        -(toReal (maximum S.p zero) - toReal (maximum S.q zero))) * w) := by -- --- PROOF ---
  have hP : ∀ p : 𝕋, 0 ≤ toReal (maximum p zero) := fun p => by
    simp only [toReal_maximum, toReal_zero, le_max_right]
  split_ifs at h ⊢
  · nlinarith [mul_nonneg (hP S.p) (sub_nonneg.mpr h.1),
      mul_nonneg (hP S.q) (sub_nonneg.mpr h.2)]
  · nlinarith [mul_nonneg (hP S.p) h.1, mul_nonneg (hP S.q) (sub_nonneg.mpr h.2)]

/-- The value of a node at any multipliers is below the row at the node's factors. -/
private theorem CrownNet.aux_value {N : ℕ} (o : AffineOptions 𝕋) {d : Vector (Bracket 𝕋) N}
    {c₀ : Bracket 𝕋} {D : Fin N → ℝ} {c : ℝ} (hD : ∀ g, (d.get g).Holds (D g)) (hc : c₀.Holds c)
    {e : ℕ → ℝ} (he : ∀ g, |e g| ≤ 1) {rows : Array (Bracket 𝕋 × Bracket 𝕋 × Bracket 𝕋)}
    {S : Array (AffineSide 𝕋 N)} (hS : CrownNet.aux_Good D e rows S) : -- --- CONCL ---
    toReal (CrownNet.step_value o d c₀ S rows).1 ≤ c + ∑ g, D g * e g := by -- --- PROOF ---
  have hall : ∀ j : Fin S.size, S[j].aux_Holds D e := fun j => (hS.1 j j.2).2
  choose A a ρ σ hA ha hρ hσ hside hown hsub using hall
  have hrow : ∀ j : Fin S.size, rows[j.val]?.getD S[j].step_rows = S[j].step_rows := fun j => by
    rw [(hS.1 j j.2).1]
    rfl
  have hval := CrownNet.aux_lagrangian o hD hc hrow hA hρ hσ
    (fun j => (S[j].aux_rows (hA j) (ha j)).1) fun j => (S[j].aux_rows (hA j) (ha j)).2.1
  -- the split neurons' own factors, each once
  let f (j : Fin S.size) : Fin N := ⟨S[j].split.own, hown j⟩
  have hf : Function.Injective f := fun i j hij =>
    Fin.ext (hS.2 i j i.2 j.2 (Fin.mk.inj_iff.mp hij))
  have hmem : ∀ g : Fin N, S.any (·.split.own = g.val) = true ↔ ∃ j, f j = g := fun g => by
    rw [Array.any_eq_true]
    exact ⟨fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, Fin.ext (of_decide_eq_true h)⟩,
      fun ⟨i, h⟩ => ⟨i.1, i.2, decide_eq_true (Fin.ext_iff.mp h)⟩⟩
  have key := CrownNet.aux_duality D he A ρ σ _ _ hf hmem hsub
    fun j => S[j].aux_constraint (hside j)
  dsimp only at hval
  linarith

/-- Polyak's step moves the multipliers only. -/
private theorem CrownNet.aux_ascend {N : ℕ} (o : AffineOptions 𝕋) {D : Fin N → ℝ} {e : ℕ → ℝ}
    {rows : Array (Bracket 𝕋 × Bracket 𝕋 × Bracket 𝕋)} {S : Array (AffineSide 𝕋 N)}
    (hS : CrownNet.aux_Good D e rows S) (value : 𝕋) (r : Vector (Bracket 𝕋) N) : -- --- CONCL ---
    CrownNet.aux_Good D e rows (CrownNet.step_ascend o S rows value r) := by -- --- PROOF ---
  unfold CrownNet.step_ascend
  extract_lets corner held g norm η
  refine ⟨fun j hj => ?_, fun i j hi hj h => ?_⟩
  · have hj' : j < S.size := by simpa using hj
    simp only [Array.getElem_mapIdx]
    exact hS.1 j hj'
  · simp only [Array.getElem_mapIdx] at h
    exact hS.2 i j (by simpa using hi) (by simpa using hj) h

/-- The best value of the steps is below the row, at multipliers of the same node. -/
private theorem CrownNet.aux_ascent {N : ℕ} (o : AffineOptions 𝕋) {d : Vector (Bracket 𝕋) N}
    {c₀ : Bracket 𝕋} {D : Fin N → ℝ} {c : ℝ} (hD : ∀ g, (d.get g).Holds (D g)) (hc : c₀.Holds c)
    {e : ℕ → ℝ} (he : ∀ g, |e g| ≤ 1) {rows : Array (Bracket 𝕋 × Bracket 𝕋 × Bracket 𝕋)}
    (steps : ℕ) {S : Array (AffineSide 𝕋 N)} (hS : CrownNet.aux_Good D e rows S)
    (Same : Array (AffineSide 𝕋 N) → Prop) (hsame : Same S)
    (hstep : ∀ S v r, Same S → Same (CrownNet.step_ascend o S rows v r))
    (top : Option (𝕋 × Array (AffineSide 𝕋 N)))
    (ht : ∀ t, top = some t → toReal t.1 ≤ c + ∑ g, D g * e g ∧ Same t.2) : -- --- CONCL ---
    toReal (CrownNet.step_ascent o d c₀ rows steps S top).1 ≤ c + ∑ g, D g * e g ∧
      Same (CrownNet.step_ascent o d c₀ rows steps S top).2 := by -- --- PROOF ---
  induction steps generalizing S top with
  | zero =>
    have hv := CrownNet.aux_value o hD hc he hS
    unfold CrownNet.step_ascent
    dsimp only
    cases top with
    | none => exact ⟨hv, hsame⟩
    | some t =>
      dsimp only
      split_ifs
      · exact ⟨hv, hsame⟩
      · exact ht t rfl
  | succ steps ih =>
    -- the step's node is the same up to its multipliers
    have hv := CrownNet.aux_value o hD hc he hS
    unfold CrownNet.step_ascent
    dsimp only
    refine ih (CrownNet.aux_ascend o hS _ _) (hstep _ _ _ hsame) _ fun t h => ?_
    rw [← Option.some.inj h]
    cases top with
    | none => exact ⟨hv, hsame⟩
    | some t =>
      dsimp only
      split_ifs
      · exact ⟨hv, hsame⟩
      · exact ht t rfl

/-- A node that holds the factors: its splits are the first of the order. -/
private def CrownNet.aux_Node {N : ℕ} (D : Fin N → ℝ) (e : ℕ → ℝ)
    (splits : Array (AffineSplit 𝕋 N)) (S : Array (AffineSide 𝕋 N)) : Prop :=
  ∀ j (h : j < S.size), splits[j]? = some S[j].split ∧ S[j].aux_Holds D e

/-- A node that holds the factors comes back so, and where it is closed the row is above the
margin. -/
private theorem CrownNet.aux_node {N : ℕ} (o : AffineOptions 𝕋) {d : Vector (Bracket 𝕋) N}
    {c₀ : Bracket 𝕋} {D : Fin N → ℝ} {c : ℝ} (hD : ∀ g, (d.get g).Holds (D g)) (hc : c₀.Holds c)
    {e : ℕ → ℝ} (he : ∀ g, |e g| ≤ 1) (margin : 𝕋) {splits : Array (AffineSplit 𝕋 N)}
    (hinj : ∀ (i j : ℕ) (s t : AffineSplit 𝕋 N), splits[i]? = some s → splits[j]? = some t →
      s.own = t.own → i = j)
    {S : Array (AffineSide 𝕋 N)} (hS : CrownNet.aux_Node D e splits S) : -- --- CONCL ---
    ((CrownNet.step_node o d c₀ margin S).1 = true → toReal margin < c + ∑ g, D g * e g) ∧
      CrownNet.aux_Node D e splits (CrownNet.step_node o d c₀ margin S).2.1 := by -- --- PROOF ---
  have hgood : CrownNet.aux_Good D e (S.map AffineSide.step_rows) S :=
    ⟨fun j hj => ⟨by simp [hj], (hS j hj).2⟩,
      fun i j hi hj h => hinj i j _ _ (hS i hi).1 (hS j hj).1 h⟩
  have key := CrownNet.aux_ascent o hD hc he o.polyak hgood (CrownNet.aux_Node D e splits) hS
    (fun S v r h j hj => by
      have hj' : j < S.size := by simpa [CrownNet.step_ascend] using hj
      have := h j hj'
      unfold CrownNet.step_ascend
      simp only [Array.getElem_mapIdx]
      exact this) none (fun t h => by simp at h)
  refine ⟨fun h => ?_, key.2⟩
  unfold CrownNet.step_node at h
  dsimp only at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · -- a side that holds the factors is not empty
    exfalso
    obtain ⟨i, hi, h⟩ := Array.any_eq_true.mp h
    rw [Array.size_map] at hi
    rw [Array.getElem_map] at h
    obtain ⟨A, a, -, -, hA, ha, -, -, hside, -⟩ := (hS i hi).2
    obtain ⟨h1, h2, h3⟩ := S[i].aux_rows hA ha
    -- its row's rounded 1-norm is above what the factors reach
    have hslack : ∀ x : 𝕋, toReal x ≤ toReal (addUp x (maximum o.emptySide zero)) := fun x => by
      have := add_le_addUp x (maximum o.emptySide zero)
      rw [toReal_maximum, toReal_zero] at this
      linarith [le_max_right (toReal o.emptySide) 0]
    have hn := abs_le.mp (CrownNet.aux_norm A he)
    have hb : ∀ {b : Bracket 𝕋} {v : ℝ}, b.Holds v → v ≤ ∑ g, |A g| →
        ltStrict (addUp S[i].step_rows.2.2.hi (maximum o.emptySide zero)) b.lo = true →
          False := fun hb hv hlt => by
      linarith [toReal_lt_of_ltStrict hlt, hb.1, h3.2, hslack S[i].step_rows.2.2.hi]
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · refine hb h1 ?_ h
      split_ifs at hside ⊢ <;> linarith [hside.1, hn.1, hn.2]
    · refine hb h2 ?_ h
      split_ifs at hside ⊢ <;> linarith [hside.2, hn.1, hn.2]
  · exact (toReal_lt_of_ltStrict h).trans_le key.1

/-- A node with other multipliers holds the same factors. -/
private theorem CrownNet.aux_moved {N : ℕ} {D : Fin N → ℝ} {e : ℕ → ℝ}
    {splits : Array (AffineSplit 𝕋 N)} {S : Array (AffineSide 𝕋 N)}
    (hS : CrownNet.aux_Node D e splits S) (p q : ℕ → 𝕋) : -- --- CONCL ---
    CrownNet.aux_Node D e splits
      (S.mapIdx fun j s => { s with p := p j, q := q j }) := by -- --- PROOF ---
  intro j hj
  have hj' : j < S.size := by simpa using hj
  simp only [Array.getElem_mapIdx]
  exact hS j hj'

/-- `CrownNet.aux_node` at a guide's numbers. -/
private theorem CrownNet.aux_guided {N : ℕ} (o : AffineOptions 𝕋) {d : Vector (Bracket 𝕋) N}
    {c₀ : Bracket 𝕋} {D : Fin N → ℝ} {c : ℝ} (hD : ∀ g, (d.get g).Holds (D g)) (hc : c₀.Holds c)
    {e : ℕ → ℝ} (he : ∀ g, |e g| ≤ 1) (margin : 𝕋) {splits : Array (AffineSplit 𝕋 N)}
    (hinj : ∀ (i j : ℕ) (s t : AffineSplit 𝕋 N), splits[i]? = some s → splits[j]? = some t →
      s.own = t.own → i = j) (g : Bool × Array (𝕋 × 𝕋))
    {S : Array (AffineSide 𝕋 N)} (hS : CrownNet.aux_Node D e splits S) : -- --- CONCL ---
    ((CrownNet.step_guided o d c₀ margin g S).1 = true → toReal margin < c + ∑ g, D g * e g) ∧
      CrownNet.aux_Node D e splits
        (CrownNet.step_guided o d c₀ margin g S).2.1 := by -- --- PROOF ---
  have hT := fun p : ℕ → 𝕋 × 𝕋 =>
    CrownNet.aux_moved hS (fun j => maximum (p j).1 zero) (fun j => maximum (p j).2 zero)
  unfold CrownNet.step_guided
  dsimp only
  split_ifs
  · refine ⟨fun h => ?_, hT fun j => g.2.getD j (zero, zero)⟩
    rcases Bool.or_eq_true _ _ ▸ h with h | h
    · exact (CrownNet.aux_node _ hD hc he margin hinj (hT _)).1 h
    · exact (CrownNet.aux_node _ hD hc he margin hinj (hT fun _ => (zero, zero))).1 h
  · exact ⟨fun h => by simp at h, hT fun j => g.2.getD j (zero, zero)⟩

/-- Where the search ends verified, the row is above the margin at the factors of every node of the
stack. -/
private theorem CrownNet.aux_search {N : ℕ} (o : AffineOptions 𝕋) {d : Vector (Bracket 𝕋) N}
    {c₀ : Bracket 𝕋} {D : Fin N → ℝ} {c : ℝ} (hD : ∀ g, (d.get g).Holds (D g)) (hc : c₀.Holds c)
    {e : ℕ → ℝ} (he : ∀ g, |e g| ≤ 1) (margin : 𝕋) {splits : Array (AffineSplit 𝕋 N)}
    (hinj : ∀ (i j : ℕ) (s t : AffineSplit 𝕋 N), splits[i]? = some s → splits[j]? = some t →
      s.own = t.own → i = j)
    (hsplits : ∀ s ∈ splits, ∃ off, ∀ p q, (⟨s, off, p, q⟩ : AffineSide 𝕋 N).aux_Holds D e)
    (guide : Option (AffineGuide 𝕋)) (fuel : ℕ)
    (stack : List (List (Array (AffineSide 𝕋 N)))) (held nodes : ℕ)
    (seen : List (AffineValue 𝕋))
    (hv : (CrownNet.step_affineSearch o d c₀ margin splits guide fuel stack held nodes seen).1 =
      true)
    {S : Array (AffineSide 𝕋 N)} (hS : S ∈ stack.flatten)
    (hin : CrownNet.aux_Node D e splits S) : -- --- CONCL ---
    toReal margin < c + ∑ g, D g * e g := by -- --- PROOF ---
  induction fuel generalizing stack held nodes seen S with
  | zero => cases stack <;> simp_all [CrownNet.step_affineSearch]
  | succ fuel ih =>
    cases stack with
    | nil => simp at hS
    | cons part stack =>
      rw [CrownNet.step_affineSearch] at hv
      set keep := part.length - max 1 o.batch with hkeep
      set batch := part.drop keep with hbatch
      set rest := if keep = 0 then stack else part.take keep :: stack with hrest
      set bounded := CrownNet.step_bounded o d c₀ margin guide nodes batch with hbounded
      set opens := (bounded.filter (!·.1)).map (·.2.1) with hopens
      -- the node is not of this batch, or in it
      have hcase : S ∈ rest.flatten ∨ S ∈ batch := by
        rw [List.flatten_cons, List.mem_append] at hS
        rcases hS with hS | hS
        · rw [← List.take_append_drop keep part, List.mem_append] at hS
          rcases hS with hS | hS
          · left
            have h0 : keep ≠ 0 := fun h0 => by simp [h0] at hS
            simp only [hrest, if_neg h0, List.flatten_cons, List.mem_append]
            exact Or.inl hS
          · exact Or.inr hS
        · left
          rw [hrest]
          split_ifs
          · exact hS
          · exact List.mem_append_right _ hS
      -- a node of the batch: closed, or open with its multipliers moved
      have hmove : S ∈ batch → toReal margin < c + ∑ g, D g * e g ∨
          ∃ T ∈ opens, CrownNet.aux_Node D e splits T := by
        intro hS
        -- its bound, by the steps or at the guide's numbers
        obtain ⟨T, hT, h1, h2⟩ : ∃ T ∈ bounded,
            (T.1 = true → toReal margin < c + ∑ g, D g * e g) ∧
              CrownNet.aux_Node D e splits T.2.1 := by
          rw [hbounded]
          cases guide with
          | none => exact ⟨_, List.mem_map_of_mem hS, CrownNet.aux_node o hD hc he margin hinj hin⟩
          | some g =>
            obtain ⟨j, hj⟩ := List.getElem?_of_mem hS
            exact ⟨_, List.mem_map_of_mem (a := (S, j)) (List.mem_zipIdx_iff_getElem?.mpr hj),
              CrownNet.aux_guided o hD hc he margin hinj (g (nodes + j)) hin⟩
        by_cases hcl : T.1 = true
        · exact Or.inl (h1 hcl)
        · exact Or.inr ⟨_, List.mem_map_of_mem (List.mem_filter.mpr
            ⟨hT, by simpa using hcl⟩), h2⟩
      split at hv
      · -- no node is open
        rename_i hopen
        rcases hcase with hS | hS
        · exact ih _ _ _ _ hv hS hin
        · rcases hmove hS with h | ⟨T, hT, -⟩
          · exact h
          · simp [List.isEmpty_iff.mp hopen] at hT
      · extract_lets held' depth child at hv
        split at hv
        · simp at hv
        · rename_i hlimit
          rw [Bool.or_eq_true, not_or] at hlimit
          rcases hcase with hS | hS
          · exact ih _ _ _ _ hv (by rw [List.flatten_cons]; exact List.mem_append_right _ hS) hin
          · rcases hmove hS with h | ⟨T, hT, hTin⟩
            · exact h
            · -- the child on the side of the next neuron
              have hsize : T.size < splits.size := by
                by_contra hle
                exact hlimit.2 (List.any_eq_true.mpr ⟨T, hT, by simpa using not_lt.mp hle⟩)
              obtain ⟨off, hoff⟩ := hsplits splits[T.size] (Array.getElem_mem hsize)
              have hchild : child off T = T.push ⟨splits[T.size], off, zero, zero⟩ := by
                simp only [child, Array.getElem?_eq_getElem hsize]
              refine ih _ _ _ _ hv (S := child off T) ?_ ?_
              · rw [List.flatten_cons, List.mem_append, List.mem_append]
                cases off
                · exact Or.inl (Or.inr (List.mem_map_of_mem hT))
                · exact Or.inl (Or.inl (List.mem_map_of_mem hT))
              · rw [hchild]
                intro j hj
                rw [Array.size_push] at hj
                by_cases hjT : j < T.size
                · rw [Array.getElem_push_lt hjT]
                  exact hTin j hjT
                · obtain rfl : j = T.size := by omega
                  rw [Array.getElem_push_eq]
                  exact ⟨Array.getElem?_eq_getElem hsize, hoff zero zero⟩

/-- A crossing neuron as a split: on the side of its input its factor is its form. -/
private theorem AffineSplit.aux_of {N n j : ℕ} {d : Vector (Bracket 𝕋) N} {D : Fin N → ℝ}
    (hD : ∀ g, (d.get g).Holds (D g)) {e : ℕ → ℝ} {ν : AffineNeuron 𝕋 N} (hj : n + j < N) {z : ℝ}
    (hz : ν.toAffineForm.Holds e z) (hl : toReal ν.l ≤ z) (hu : z ≤ toReal ν.u)
    (hh : 0 < toReal ν.half) (hr : Real.relu z = toReal ν.slope * z + toReal ν.half +
      toReal ν.half * e (n + j)) : -- --- CONCL ---
    ∃ off, ∀ p q, (⟨AffineSplit.step_of n d ν j, off, p, q⟩ : AffineSide 𝕋 N).aux_Holds
      D e := by -- --- PROOF ---
  obtain ⟨A, a, hA, ha, rfl⟩ := hz
  set w := ∑ g, A g * e g with hw
  have hown : (d[n + j]?.getD (Bracket.point zero)).Holds (D ⟨n + j, hj⟩) := by
    have := hD ⟨n + j, hj⟩
    simpa [Vector.get, hj] using this
  have hratio := (Bracket.holds_point ν.slope).div hh
  have hone : (Bracket.point (one : 𝕋)).Holds 1 := ⟨toReal_one.le, toReal_one.ge⟩
  have hrest := (hone.sub (Bracket.holds_point ν.slope)).div hh
  have hne := hh.ne'
  rcases le_total (a + w) 0 with hs | hs
  · -- inactive: `0 = s z + h + h ε`
    have he : e (n + j) = -1 - toReal ν.slope / toReal ν.half * (a + w) := by
      rw [Real.relu, max_eq_right hs] at hr
      field_simp
      linarith
    refine ⟨true, fun p q => ⟨A, a, _, _, hA, ha, (hratio.mul hown).neg,
      ((hone.add (hratio.mul ha)).mul hown).neg, ⟨hs, hl⟩, hj, ?_⟩⟩
    change D ⟨n + j, hj⟩ * e (n + j) = _
    rw [he, ← hw]
    ring
  · -- active: `z = s z + h + h ε`
    have he : e (n + j) = (1 - toReal ν.slope) / toReal ν.half * (a + w) - 1 := by
      rw [Real.relu, max_eq_left hs] at hr
      field_simp
      linarith
    refine ⟨false, fun p q => ⟨A, a, _, _, hA, ha, hrest.mul hown,
      ((hrest.mul ha).sub hone).mul hown, ⟨hs, hu⟩, hj, ?_⟩⟩
    change D ⟨n + j, hj⟩ * e (n + j) = _
    rw [he, ← hw]
    ring


-- =======================================  MAIN THEOREM  ======================================= --

theorem CrownNet.affineBab_verified (F : CrownNet 𝕋 n k) (α : List (Array 𝕋))
    (Λ : Vec 𝕋 k) (b : 𝕋) (x₀ r : Vec 𝕋 n) (margin : 𝕋) (o : AffineOptions 𝕋)
    (guide : Option (AffineGuide 𝕋)) (hv : (F.affineBab α Λ b x₀ r margin o guide).1 = true)
    {x : Vec ℝ n} {y : Vec ℝ k} (hx : ∀ j, |x j - toReal (x₀ j)| ≤ toReal (r j))
    (h : F.Traces x y) : -- --- CONCL ---
    toReal margin < ∑ i, toReal (Λ i) * y i - toReal b := by -- --- PROOF ---
  have H := F.affineForms_hold α x₀ r Λ hx h
  unfold CrownNet.affineBab at hv
  generalize F.affineForms α x₀ r Λ = T at hv H
  obtain ⟨N, neurons, row⟩ := T
  obtain ⟨e, he, ⟨D, c, hD, hc, hval⟩, hneurons⟩ := H
  dsimp only at hv hD hc hneurons D
  rw [hval]
  have hc₀ : (row.center - Bracket.point b).Holds (c - toReal b) := hc.sub (Bracket.holds_point b)
  have hgoal : c + ∑ g, D g * e g - toReal b = c - toReal b + ∑ g, D g * e g := by ring
  rw [hgoal]
  split at hv
  · -- the row's bound on the whole box
    rename_i hroot
    have h1 := toReal_lt_of_ltStrict hroot
    have h2 := (hc₀.sub (Bracket.holds_sum fun g => (hD g).abs)).1
    linarith [(abs_le.mp (CrownNet.aux_norm D he)).1]
  split at hv
  · simp at hv
  -- the splits: each neuron once, on the side of its input
  generalize hsp : List.map (fun x : AffineSplit 𝕋 N × Option 𝕋 => x.1)
    (List.mergeSort _ _) = splits at hv
  let own (S : AffineSplit 𝕋 N) := S.own
  have hperm : splits.Perm
      (neurons.zipIdx.map fun (ν, j) => AffineSplit.step_of n row.coef ν j) := by
    rw [← hsp]
    refine ((List.mergeSort_perm _ _).map _).trans ?_
    rw [List.map_map, List.map_map]
    exact .refl _
  have hnodup : (splits.map own).Nodup := by
    refine (hperm.map own).nodup_iff.mpr ?_
    rw [List.map_map]
    have : (own ∘ fun p : AffineNeuron 𝕋 N × ℕ => AffineSplit.step_of n row.coef p.1 p.2) =
        (n + ·) ∘ Prod.snd := rfl
    rw [this, ← List.map_map, List.zipIdx_map_snd]
    exact (List.nodup_range' ..).map fun a b h => Nat.add_left_cancel h
  -- so two places of the order with one factor are the same
  have hinj : ∀ (i j : ℕ) (s t : AffineSplit 𝕋 N), splits.toArray[i]? = some s →
      splits.toArray[j]? = some t → s.own = t.own → i = j := by
    intro i j s t hi hj hst
    rw [List.getElem?_toArray] at hi hj
    obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hi
    obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.mp hj
    exact (List.Nodup.getElem_inj_iff hnodup (hi := by simpa using hi')
      (hj := by simpa using hj')).mp (by simpa using hst)
  have hsplits : ∀ s ∈ splits, ∃ off, ∀ p q,
      (⟨s, off, p, q⟩ : AffineSide 𝕋 N).aux_Holds D e := by
    intro s hs
    obtain ⟨⟨ν, j⟩, hν, rfl⟩ := List.mem_map.mp (hperm.mem_iff.mp hs)
    obtain ⟨hj, z, hz, hl, hu, hh, hr⟩ := hneurons j ν (List.mem_zipIdx_iff_getElem?.mp hν)
    exact AffineSplit.aux_of hD hj hz hl hu hh hr
  -- the root's child on the side of the first neuron
  split at hv
  · simp at hv
  · rename_i s rest
    obtain ⟨off, hoff⟩ := hsplits s List.mem_cons_self
    refine CrownNet.aux_search o hD hc₀ he margin hinj (fun s h => hsplits s (by simpa using h))
      guide o.batches _ _ _ _ hv (S := #[⟨s, off, zero, zero⟩]) ?_ ?_
    · cases off <;> simp
    · intro j hj
      obtain rfl : j = 0 := by simpa using hj
      exact ⟨by simp, hoff zero zero⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
