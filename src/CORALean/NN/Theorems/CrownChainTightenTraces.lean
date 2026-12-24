module

public import CORALean.NN.Operations.CrownChainTighten
public import CORALean.NN.Theorems.CrownChainAppendTraces
public import CORALean.NN.Theorems.CrownChainBestBoundLe
public import CORALean.NN.Theorems.CrownNetAppendTraces
public import CORALean.NN.Theorems.CrownNetSameFormTraces

@[expose] public section

/-!
# CROWN's bounds of the layers of a chain hold

What a chain maps `x` to within its bounds, it does within the cut ones: each cut is a backward
bound of the layers before (`CrownChain.bestBound_le`), an equal operand has the same value
(`CrownNet.sameForm_traces`), and a relaxation that encloses its function on every box within the
bounds does so within smaller ones.

## Inputs
* `F` – the chain
* `products` – the share of McCormick's planes to start with
* `x₀` – the box's center
* `r` – the box's radius
* `o` – Adam's numbers
* `steps` – the steps of each ascent
* `step` – Adam's step
* `x` – a point of the box
* `y` – its outputs

## Hypotheses
* `hx` – the point lies in the box
* `h` – the chain maps `x` to `y`, every layer within its bounds

## Conclusion
* the chain with the cut bounds maps `x` to `y`, every layer within them
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n k : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

omit [ToRat 𝕋] in
/-- The cut bounds hold where the bounds do, and lie within them. -/
private theorem CrownChain.aux_cut {m : ℕ} {bound : Vec 𝕋 m → 𝕋} {z : Vec ℝ m}
    (hb : ∀ Λ, toReal (bound Λ) ≤ ∑ i, toReal (Λ i) * z i) (free : Fin m → Bool)
    {copy : Fin m → Fin m} (hc : ∀ i, z (copy i) = z i) {l u : Vec 𝕋 m}
    (hz : ∀ i, toReal (l i) ≤ z i ∧ z i ≤ toReal (u i)) (i : Fin m) : -- --- CONCL ---
    let B := (CrownChain.step_cut bound free copy l u).get i
    (toReal (l i) ≤ toReal B.1 ∧ toReal B.1 ≤ z i) ∧ z i ≤ toReal B.2 ∧ toReal B.2 ≤ toReal
      (u i) := by -- --- PROOF ---
  have get : ∀ {N : ℕ} {β : Type} (f : Fin N → β) (k : Fin N), (Vector.ofFn f).get k = f k :=
    fun f k => by rw [Vector.get]; simp
  have unit : ∀ (a : 𝕋) (i : Fin m), ∑ j, toReal (if j = i then a else zero) * z j = toReal a * z
      i := by
    intro a i
    rw [Finset.sum_eq_single i (fun j _ hj => ?_) (fun h => absurd (Finset.mem_univ _) h)]
    · simp
    · simp [hj, toReal_zero]
  -- the bounded entries
  have own : ∀ i, let B := if free i && decide (copy i = i) then
      (maximum (l i) (bound fun j => if j = i then one else zero),
        minimum (u i) (neg (bound fun j => if j = i then neg one else zero))) else (l i, u i)
      toReal B.1 ≤ z i ∧ z i ≤ toReal B.2 := by
    intro i
    dsimp only
    split_ifs
    · have h1 := hb fun j => if j = i then one else zero
      have h2 := hb fun j => if j = i then neg one else zero
      rw [unit, toReal_one, one_mul] at h1
      rw [unit, toReal_neg, toReal_one, neg_one_mul] at h2
      simp only [toReal_maximum, toReal_minimum, toReal_neg]
      exact ⟨max_le (hz i).1 h1, le_min (hz i).2 (by linarith)⟩
    · exact hz i
  obtain ⟨h1, h2⟩ := own (copy i)
  rw [hc] at h1 h2
  set B : 𝕋 × 𝕋 := if free (copy i) && decide (copy (copy i) = copy i) then
      (maximum (l (copy i)) (bound fun j => if j = copy i then one else zero),
        minimum (u (copy i)) (neg (bound fun j => if j = copy i then neg one else zero)))
    else (l (copy i), u (copy i)) with hB
  -- the entry with its copy's bounds
  have e : (CrownChain.step_cut bound free copy l u).get i =
      if le (maximum (l i) B.1) (minimum (u i) B.2) then (maximum (l i) B.1, minimum (u i) B.2)
      else (l i, u i) := by
    simp only [CrownChain.step_cut, get, hB]
  rw [e]
  dsimp only
  split_ifs
  · simp only [toReal_maximum, toReal_minimum]
    exact ⟨⟨le_max_left _ _, max_le (hz i).1 h1⟩, le_min (hz i).2 h2, min_le_left _ _⟩
  · exact ⟨⟨le_rfl, (hz i).1⟩, (hz i).2, le_rfl⟩

omit [ToRat 𝕋] in
/-- Lines that hold on the boxes within the bounds do so within smaller ones. -/
private theorem CrownChain.aux_mono {n : ℕ} {p : Fin n → Bool} {R : Option (Relaxation 𝕋)}
    {σ : ℝ → ℝ}
    {l u l' u' : Vec 𝕋 n} (h : CrownChain.LinesHold p R σ l u)
      (hl : ∀ i, toReal (l i) ≤ toReal (l' i))
    (hu : ∀ i, toReal (u' i) ≤ toReal (u i)) : -- --- CONCL ---
    CrownChain.LinesHold p R σ l' u' := by -- --- PROOF ---
  cases R with
  | none => exact h
  | some R =>
    intro i hp a b t ha hb h1 h2
    exact h i hp a b t ((hl i).trans ha) (hb.trans (hu i)) h1 h2

/-- The layers after `pre`, their bounds cut, trace what they traced. -/
private theorem CrownChain.aux_layers {n : ℕ} (products : Option 𝕋) {x₀ r : Vec 𝕋 n}
    {o : SetBasedNet.AdamOptions 𝕋} {steps : ℕ} {step : 𝕋} {x : Vec ℝ n}
    (hx : ∀ j, |x j - toReal (x₀ j)| ≤ toReal (r j)) {m k : ℕ} (F : CrownChain 𝕋 m k)
    (earlier : Bool) (pre : CrownChain 𝕋 n m) (lin : Σ a, CrownNet 𝕋 a m) {z : Vec ℝ m}
    {y : Vec ℝ k} (hpre : pre.Traces x z) (hlin : ∃ z₀, lin.2.Traces z₀ z)
      (h : F.Traces z y) : -- --- CONCL ---
    (CrownChain.step_layers products x₀ r o steps step F earlier pre lin).Traces z
      y := by -- --- PROOF ---
  have get : ∀ {N : ℕ} {β : Type} (f : Fin N → β) (k : Fin N), (Vector.ofFn f).get k = f k :=
    fun f k => by rw [Vector.get]; simp
  -- the bounds of a layer, cut or not
  have cut : ∀ {m : ℕ} (pre : CrownChain 𝕋 n m) {z : Vec ℝ m}, pre.Traces x z → ∀ (e : Bool)
      (free : Fin m → Bool) (copy : Fin m → Fin m), (∀ i, z (copy i) = z i) → ∀ {l u : Vec 𝕋 m},
      (∀ i, toReal (l i) ≤ z i ∧ z i ≤ toReal (u i)) → ∀ i,
      let B := (if e then CrownChain.step_cut
        (fun Λ => pre.bestBound products Λ x₀ r o steps step) free copy l u
        else Vector.ofFn fun i => (l i, u i)).get i
      (toReal (l i) ≤ toReal B.1 ∧ toReal B.1 ≤ z i) ∧ z i ≤ toReal B.2 ∧
        toReal B.2 ≤ toReal (u i) := by
    intro m pre z hpre e free copy hc l u hz i
    cases e
    · simp only [Bool.false_eq_true, if_false, get]
      exact ⟨⟨le_rfl, (hz i).1⟩, (hz i).2, le_rfl⟩
    · simp only [if_true]
      exact CrownChain.aux_cut (fun Λ => pre.bestBound_le products Λ x₀ r o steps step hx hpre) free
        hc hz i
  -- layer by layer
  induction F generalizing earlier with
  | nil => exact h
  | linear W b rest ih =>
    obtain ⟨z₀, hz₀⟩ := hlin
    exact ih earlier _ _ (pre.append_traces (.linear W b .nil) hpre rfl)
      ⟨z₀, lin.2.append_traces (.linear W b .nil) hz₀ rfl⟩ h
  | act p R l u rest ih =>
    -- the cut bounds hold, and so do the lines on them
    obtain ⟨hz, σ, hR, ht⟩ := h
    have hI := cut pre hpre earlier
      (fun i => !p i && (R.isSome || (ltStrict (l i) zero && ltStrict zero (u i)))) id
      (fun _ => rfl) hz
    have hbox := fun i => (⟨(hI i).1.2, (hI i).2.1⟩ : _ ∧ _)
    have hL := CrownChain.aux_mono hR (fun i => (hI i).1.1) fun i => (hI i).2.2
    exact ⟨hbox, σ, hL, ih true _ _ (pre.append_traces (.act p R _ _ .nil) hpre
      ⟨hbox, σ, hL, rfl⟩) ⟨_, rfl⟩ ht⟩
  | @product c q k l u m bl bu w rest ih =>
    -- the operands, a copy with the bounds of the first
    obtain ⟨hw, hz, hl, h0, ht⟩ := h
    obtain ⟨z₀, hz₀⟩ := hlin
    have hI := cut pre hpre (earlier && products.isSome) (fun i => c ≤ i.val)
      (fun i => ((List.finRange (c + (q + q))).find? fun j =>
        c ≤ j.val && lin.2.sameForm j i).getD i) (fun i => by
        cases hf : (List.finRange (c + (q + q))).find? fun j =>
          c ≤ j.val && lin.2.sameForm j i with
        | none => rfl
        | some j =>
          have hj := List.find?_some hf
          rw [Bool.and_eq_true] at hj
          exact lin.2.sameForm_traces hz₀ hj.2) hz
    have hbox := fun i => (⟨(hI i).1.2, (hI i).2.1⟩ : _ ∧ _)
    exact ⟨hw, hbox, hl, h0, ih true _ _ (pre.append_traces (.product _ _ m bl bu w .nil) hpre
      ⟨hw, hbox, hl, h0, rfl⟩) ⟨_, rfl⟩ ht⟩
  | softmax S rest ih =>
    -- the arguments, then the sums through the exponentials' lines
    obtain ⟨h1, h2, hz, hs, hR, hR', ht⟩ := h
    have hI := cut pre hpre earlier (fun i => !S.p i) id (fun _ => rfl) hz
    have hbox := fun i => (⟨(hI i).1.2, (hI i).2.1⟩ : _ ∧ _)
    have hL := CrownChain.aux_mono hR (fun i => (hI i).1.1) fun i => (hI i).2.2
    have hmid := fun l u hb (hl : CrownChain.LinesHold S.p (some S.R) Real.exp l u) =>
      pre.append_traces (.act S.p (some S.R) l u (.linear S.W S.b .nil)) hpre
        (y := fun i => ∑ j, toReal (S.W i j) * CrownChain.mapUnless S.p Real.exp _ j + toReal
          (S.b i))
        ⟨hb, Real.exp, hl, rfl⟩
    have hJ := cut _ (hmid _ _ hbox hL) true (fun i => !S.p' i) id (fun _ => rfl) hs
    have hbox' := fun i => (⟨(hJ i).1.2, (hJ i).2.1⟩ : _ ∧ _)
    have hL' := CrownChain.aux_mono hR' (fun i => (hJ i).1.1) fun i => (hJ i).2.2
    exact ⟨h1, h2, hbox, hbox', hL, hL', ih true _ _ (pre.append_traces (.softmax _ .nil) hpre
      ⟨h1, h2, hbox, hbox', hL, hL', rfl⟩) ⟨_, rfl⟩ ht⟩


-- =======================================  MAIN THEOREM  ======================================= --

theorem CrownChain.tighten_traces (F : CrownChain 𝕋 n k) (products : Option 𝕋)
    (x₀ r : Vec 𝕋 n) (o : SetBasedNet.AdamOptions 𝕋) (steps : ℕ) (step : 𝕋) {x : Vec ℝ n}
    {y : Vec ℝ k} (hx : ∀ j, |x j - toReal (x₀ j)| ≤ toReal (r j)) (h : F.Traces x y) :
    (F.tighten products x₀ r o steps step).Traces x y :=
  CrownChain.aux_layers products hx F false .nil ⟨_, .nil⟩ rfl ⟨_, rfl⟩ h

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
