module

public import CORALean.NN.Operations.SetBasedNetCrownBounding
public import CORALean.NN.Theorems.SetBasedNetCloseEmptyKeepsReached
public import CORALean.NN.Theorems.SetBasedNetExcludedEqFalse
public import CORALean.NN.Theorems.SetBasedNetRowLowerBoundsLe
public import CORALean.NN.Theorems.ZonotopeContainsAtOfRadii
public import CORALean.NN.Theorems.ReluLayerHeldChainEnclosesSharing
public import CORALean.NN.Theorems.ReluLayerHeldRecordTraces
public import CORALean.NN.Theorems.CrownNetAlphaBoundLe

@[expose] public section

/-!
# The bounding `zonotope-alpha` is sound at every slope

No polytope is excluded that the real network of the chain reaches from the box. CROWN's bound of a
row holds at any slopes (`CrownNet.alphaBound_le` on the record of the forward pass),
so do the best of several and the better of it and the zonotope's; the zonotope at any slopes
encloses the network (`ReluLayer.encloseChain_enclosesSharing`), so its lower bounds hold. The
ascent of the slopes and when it stops play no part.

## Inputs
* `n` – the inputs
* `L` – the layers
* `gens` – the input dimensions with a generator
* `slots` – the neurons whose errors get a generator, per ReLU layer
* `A` – rows of the polytopes
* `b` – offsets of the rows
* `pc` – the case of each polytope
* `margin` – what a row's lower bound must exceed
* `o` – the options

## Hypotheses
* none

## Conclusion
* the bounding excludes no polytope that the real network reaches
-/

-- Authors:       Claude Opus 5.6, Claude Sonnet 5.6
-- Written:       21-December-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n k P K : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- Lower bounds that hold exclude no polytope that is reached. -/
private theorem SetBasedNet.aux_excluded {H : SetBasedNet.Side → Vec ℝ n → Prop}
    {f : Vec ℝ n → Vec ℝ k} {A : Fin P → Mat 𝕋 K k}
    {b : Fin P → Vec 𝕋 K} {pc : Fin P → ℕ} {margin : 𝕋} {x r : Vector 𝕋 n} {c : ℕ}
    {lower : Array 𝕋} {σ : List SetBasedNet.Side}
    (hS : SetBasedNet.RowsHold H f A b (x, r, c, lower, σ)) :
    SetBasedNet.KeepsReached H f A b pc margin x r c σ
      (SetBasedNet.excluded K margin pc lower c) :=
  fun z hz hσ p hpc hbad => SetBasedNet.excluded_eq_false margin pc _ hpc fun i =>
    (hS z hz hσ p i).trans (hbad i)

/-- Two sound sets of exclusions together are sound. -/
private theorem SetBasedNet.aux_or {H : SetBasedNet.Side → Vec ℝ n → Prop}
    {f : Vec ℝ n → Vec ℝ k} {A : Fin P → Mat 𝕋 K k}
    {b : Fin P → Vec 𝕋 K} {pc : Fin P → ℕ} {margin : 𝕋} {x r : Vector 𝕋 n} {c : ℕ}
    {σ : List SetBasedNet.Side} {e e' : List Bool}
    (h : SetBasedNet.KeepsReached H f A b pc margin x r c σ e)
    (h' : SetBasedNet.KeepsReached H f A b pc margin x r c σ e') : -- --- CONCL ---
    SetBasedNet.KeepsReached H f A b pc margin x r c σ
      (List.zipWith (· || ·) e e') := by -- --- PROOF ---
  intro z hz hσ p hpc hbad
  have h1 := h z hz hσ p hpc hbad
  have h2 := h' z hz hσ p hpc hbad
  rw [List.getD_eq_getElem?_getD] at h1 h2 ⊢
  rw [List.getElem?_zipWith]
  cases h3 : e[p.val]? <;> cases h4 : e'[p.val]? <;> simp_all

/-- CROWN's bound of a row over the steps of its slopes holds on the box: the record of its forward
pass traces the real network. -/
private theorem SetBasedNet.aux_record {n : ℕ} {L : List (ReluLayer 𝕋)} {gens : List (Fin n)}
    {slots : List (GraphSlots 𝕋)}
    (Λ : Vec 𝕋 (ReluLayer.outDim n L)) (o : SetBasedNet.AdamOptions 𝕋) (steps : ℕ) (step : 𝕋)
    {x r : Vector 𝕋 n} {σ : List SetBasedNet.Side} {z : Vec ℝ n}
    (hz : ∀ j, |z j - toReal (x.get j)| ≤ toReal (r.get j))
    (hσ : ∀ a ∈ σ, ReluLayer.HoldsSide n L a z) : -- --- CONCL ---
    toReal ((ReluLayer.heldRecord n L σ slots (Zonotope.ofRadii gens x r)).alphaBound Λ
      (fun j => x.get j) (fun j => r.get j) o steps step) ≤
        ∑ j, toReal (Λ j) * ReluLayer.chainReal n L z j := by -- --- PROOF ---
  obtain ⟨β, hβ, hX⟩ := Zonotope.containsAt_ofRadii gens x r hz
  exact CrownNet.alphaBound_le _ Λ _ _ o steps step hz
    (ReluLayer.heldRecord_traces n L σ slots _ hβ hX hσ)

omit [SoundFloatArithmetic 𝕋] in
/-- Entry `p K + i` of the entries of the pairs `(p, i)` in order. -/
private theorem SetBasedNet.aux_pairs (G : Fin P → Fin K → 𝕋) (p : Fin P)
    (i : Fin K) : -- --- CONCL ---
    (((List.finRange P).flatMap fun p => (List.finRange K).map (G p)).toArray).getD
      (p.val * K + i.val) zero = G p i := by -- --- PROOF ---
  -- entry `j K + i` of the pairs of any polytopes `l`
  have key : ∀ (l : List (Fin P)) (j : ℕ), (l.flatMap fun p => (List.finRange K).map
      (G p))[j * K + i.val]? = l[j]?.map fun p => G p i := by
    intro l
    induction l with
    | nil => simp
    | cons q l ih =>
      intro j
      rw [List.flatMap_cons]
      cases j with
      | zero =>
        rw [zero_mul, zero_add, List.getElem?_append_left (by simp)]
        simp
      | succ j =>
        -- past the `K` entries of the first polytope
        have e : (j + 1) * K + i.val = ((List.finRange K).map (G q)).length + (j * K + i.val) := by
          simp only [List.length_map, List.length_finRange]
          ring
        rw [e, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, ih]
        simp
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, key]
  simp

/-- The better of bounds that hold holds. -/
private theorem SetBasedNet.aux_better {n : ℕ} {L : List (ReluLayer 𝕋)} {gens : List (Fin n)}
    {slots : List (GraphSlots 𝕋)}
    {A : Fin P → Mat 𝕋 K (ReluLayer.outDim n L)} {b : Fin P → Vec 𝕋 K}
    {S : Vector 𝕋 n × Vector 𝕋 n × ℕ × Array 𝕋 × List SetBasedNet.Side}
    (hS : SetBasedNet.RowsHold (ReluLayer.HoldsSide n L) (ReluLayer.chainReal n L) A b S)
    (rows : Fin P → Bool)
    {bound : CrownNet 𝕋 n (ReluLayer.outDim n L) → Vec 𝕋 (ReluLayer.outDim n L) → 𝕋}
    (hb : ∀ p i (z : Vec ℝ n), (∀ j, |z j - toReal (S.1.get j)| ≤ toReal (S.2.1.get j)) →
      (∀ a ∈ S.2.2.2.2, ReluLayer.HoldsSide n L a z) → toReal (bound (ReluLayer.heldRecord n L
        S.2.2.2.2 slots (Zonotope.ofRadii gens S.1 S.2.1)) (A p i)) ≤
        ∑ j, toReal (A p i j) * ReluLayer.chainReal n L z j) : -- --- CONCL ---
    SetBasedNet.RowsHold (ReluLayer.HoldsSide n L) (ReluLayer.chainReal n L) A b
      (S.1, S.2.1, S.2.2.1, SetBasedNet.step_better n L S.2.2.2.2 gens slots A b S.1 S.2.1 rows
        bound S.2.2.2.1, S.2.2.2.2) := by -- --- PROOF ---
  intro z hz hσ p i
  simp only [SetBasedNet.step_better]
  rw [SetBasedNet.aux_pairs]
  have h1 := hS z hz hσ p i
  split_ifs
  · rw [toReal_maximum]
    exact max_le h1 (by linarith [subDown_le_sub (bound (ReluLayer.heldRecord n L S.2.2.2.2
      slots (Zonotope.ofRadii gens S.1 S.2.1)) (A p i)) (b p i), hb p i z hz hσ])
  · exact h1

/-- The exclusions after CROWN's slopes are sound. -/
private theorem SetBasedNet.aux_crownSlopes {n : ℕ} {L : List (ReluLayer 𝕋)} {gens : List (Fin n)}
    {slots : List (GraphSlots 𝕋)}
    {A : Fin P → Mat 𝕋 K (ReluLayer.outDim n L)} {b : Fin P → Vec 𝕋 K} {pc : Fin P → ℕ}
    {margin : 𝕋} {o : SetBasedNet.SlopeOptions 𝕋}
    {S : Vector 𝕋 n × Vector 𝕋 n × ℕ × Array 𝕋 × List SetBasedNet.Side}
    (hS : SetBasedNet.RowsHold (ReluLayer.HoldsSide n L) (ReluLayer.chainReal n L) A b S)
    {e : List Bool}
    (he : SetBasedNet.KeepsReached (ReluLayer.HoldsSide n L) (ReluLayer.chainReal n L) A b pc
      margin S.1 S.2.1 S.2.2.1 S.2.2.2.2 e) : -- --- CONCL ---
    SetBasedNet.KeepsReached (ReluLayer.HoldsSide n L) (ReluLayer.chainReal n L) A b pc margin
      S.1 S.2.1 S.2.2.1 S.2.2.2.2 (SetBasedNet.step_crownSlopes n L S.2.2.2.2 gens slots A b pc
        margin o S.1 S.2.1 S.2.2.1 S.2.2.2.1 e).1 := by -- --- PROOF ---
  unfold SetBasedNet.step_crownSlopes
  split_ifs
  · exact he
  · refine SetBasedNet.aux_or he (SetBasedNet.aux_excluded ?_)
    exact SetBasedNet.aux_better hS _ fun p i z hz hσ =>
      SetBasedNet.aux_record _ o.toAdamOptions o.steps o.step hz hσ

/-- What an enclosure at any slopes excludes is sound. -/
private theorem SetBasedNet.aux_enclose {n : ℕ} {L : List (ReluLayer 𝕋)} {gens : List (Fin n)}
    {slots : List (GraphSlots 𝕋)}
    {A : Fin P → Mat 𝕋 K (ReluLayer.outDim n L)} {b : Fin P → Vec 𝕋 K} {pc : Fin P → ℕ}
    {margin : 𝕋} (x r : Vector 𝕋 n) (c : ℕ) (σ : List SetBasedNet.Side)
    (α : List (Array 𝕋)) : -- --- CONCL ---
    SetBasedNet.KeepsReached (ReluLayer.HoldsSide n L) (ReluLayer.chainReal n L) A b pc margin x r
      c σ (SetBasedNet.excluded K margin pc (SetBasedNet.rowLowerBounds A b
        (ReluLayer.heldChain n L σ slots α (Zonotope.ofRadii gens x r)).materialise)
        c) := by -- --- PROOF ---
  refine SetBasedNet.aux_excluded fun z hz hσ p i => ?_
  obtain ⟨β, hβ, hX⟩ := Zonotope.containsAt_ofRadii gens x r hz
  obtain ⟨-, γ, -, -, hY⟩ := ReluLayer.heldChain_enclosesSharing n L σ slots α _ β z hβ hX hσ
  exact SetBasedNet.rowLowerBounds_le A b _ p i (γ := fun g => γ g.1)
    (by rw [Zonotope.materialise_eq]; exact hY)

/-- A relation that a step keeps, box by box. -/
private theorem SetBasedNet.aux_zipWith {α β γ : Type} {R : α → β → Prop} {Q : α → γ → Prop}
    {g : β → γ → γ} {l : List α} {l₁ : List β} {l₂ : List γ} (h₁ : List.Forall₂ R l l₁)
    (h₂ : List.Forall₂ Q l l₂) (h : ∀ a b c, R a b → Q a c → Q a (g b c)) :
    List.Forall₂ Q l (List.zipWith g l₁ l₂) := by
  induction h₁ generalizing l₂ with
  | nil => cases h₂; exact .nil
  | cons hab _ ih => cases h₂ with
    | cons hac h₂ => exact .cons (h _ _ _ hab hac) (ih h₂)

/-- The exclusions after the steps on the zonotope's slopes are sound. -/
private theorem SetBasedNet.aux_zonotopeSlopes {n : ℕ} {L : List (ReluLayer 𝕋)}
    {gens : List (Fin n)} {slots : List (GraphSlots 𝕋)}
    {A : Fin P → Mat 𝕋 K (ReluLayer.outDim n L)} {b : Fin P → Vec 𝕋 K} {pc : Fin P → ℕ}
    {margin : 𝕋} {o : SetBasedNet.SlopeOptions 𝕋}
    {sets : List (Vector 𝕋 n × Vector 𝕋 n × ℕ × Array 𝕋 × List SetBasedNet.Side)}
    {boxes : List (Vector 𝕋 n × Vector 𝕋 n × ℕ × List SetBasedNet.Side × List Bool)}
    (h : List.Forall₂ (fun S T => T.1 = S.1 ∧ T.2.1 = S.2.1 ∧ T.2.2.1 = S.2.2.1 ∧
      T.2.2.2.1 = S.2.2.2.2 ∧ SetBasedNet.KeepsReached (ReluLayer.HoldsSide n L)
        (ReluLayer.chainReal n L) A b pc margin S.1 S.2.1 S.2.2.1 S.2.2.2.2 T.2.2.2.2)
      sets boxes) : -- --- CONCL ---
    List.Forall₂ (fun S e => SetBasedNet.KeepsReached (ReluLayer.HoldsSide n L)
      (ReluLayer.chainReal n L) A b pc margin S.1 S.2.1 S.2.2.1 S.2.2.2.2 e.1) sets
      (SetBasedNet.step_zonotopeSlopes n L gens slots A b pc margin o boxes) := by -- --- PROOF ---
  -- the invariant of the steps: every box's exclusions so far are sound
  let Inv := fun (S : Vector 𝕋 n × Vector 𝕋 n × ℕ × Array 𝕋 × List SetBasedNet.Side)
      (T : List Bool × List (Array 𝕋 × Array 𝕋 × Array 𝕋) ×
        Zonotope (Vec 𝕋 (ReluLayer.outDim n L)) × List (Array 𝕋)) =>
    SetBasedNet.KeepsReached (ReluLayer.HoldsSide n L) (ReluLayer.chainReal n L) A b pc margin S.1
      S.2.1 S.2.2.1 S.2.2.2.2 T.1
  -- the steps keep it: a box that is closed stays, an open one adds what a zonotope excludes
  unfold SetBasedNet.step_zonotopeSlopes
  rw [List.forall₂_map_right_iff]
  refine List.foldlRecOn (motive := fun (s : List (List Bool × List (Array 𝕋 × Array 𝕋 × Array 𝕋) ×
    Zonotope (Vec 𝕋 (ReluLayer.outDim n L)) × List (Array 𝕋)) × ℕ) =>
    List.Forall₂ Inv sets s.1) _ _ ?_ ?_
  · rw [List.forall₂_map_right_iff]
    exact h.imp fun _ _ h => h.2.2.2.2
  · intro s hs t _
    dsimp only
    split
    · exact hs
    · refine SetBasedNet.aux_zipWith h hs fun S T U ⟨h1, h2, h3, h4, _⟩ hU => ?_
      simp only [h1, h2, h3, h4]
      split_ifs
      · exact hU
      · exact SetBasedNet.aux_or hU (SetBasedNet.aux_enclose _ _ _ _ _)

/-- A relation of the second list, read off the lists zipped. -/
private theorem SetBasedNet.aux_zipRight {α β γ : Type} {R : α → β → Prop} {Q : α → γ → Prop}
    {l : List α} {l₁ : List β} {l₂ : List γ} (h₁ : List.Forall₂ R l l₁)
    (h₂ : List.Forall₂ Q l l₂) :
    List.Forall₂ (fun a x => Q a x.2) l (l₁.zip l₂) := by
  induction h₁ generalizing l₂ with
  | nil => cases h₂; exact .nil
  | cons _ _ ih => cases h₂ with
    | cons hac h₂ => exact .cons hac (ih h₂)

/-- A list zipped with one related to it, box by box, each a member of the first. -/
private theorem SetBasedNet.aux_zipSelf {α β : Type} {R : α → β → Prop} {Q : α → α × β → Prop}
    {l : List α} {l₁ : List β} (h₁ : List.Forall₂ R l l₁)
    (h : ∀ a b, a ∈ l → R a b → Q a (a, b)) : -- --- CONCL ---
    List.Forall₂ Q l (l.zip l₁) := by -- --- PROOF ---
  induction h₁ with
  | nil => exact .nil
  | cons hab _ ih =>
    rw [List.zip_cons_cons]
    exact .cons (h _ _ List.mem_cons_self hab)
      (ih fun a b ha => h a b (List.mem_cons_of_mem _ ha))


-- =======================================  MAIN THEOREM  ======================================= --

theorem SetBasedNet.crownBounding_keepsReached (n : ℕ) (L : List (ReluLayer 𝕋))
    (gens : List (Fin n)) (slots : List (GraphSlots 𝕋))
    (A : Fin P → Mat 𝕋 K (ReluLayer.outDim n L)) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ)
    (margin : 𝕋) (o : SetBasedNet.SlopeOptions 𝕋) : -- --- CONCL ---
    (SetBasedNet.crownBounding n L gens slots A b pc margin o).KeepsReached
      (ReluLayer.HoldsSide n L) (ReluLayer.chainReal n L) A b pc margin := by -- --- PROOF ---
  intro sets hS
  simp only [SetBasedNet.crownBounding]
  -- the boxes after CROWN's bound: their lower bounds hold still
  generalize hopen : (Vector.ofFn fun p : Fin P => _) = open'
  generalize hck : List.map _ sets = checked
  have hchecked : List.Forall₂ (fun S (T : Vector 𝕋 n × Vector 𝕋 n × ℕ × Array 𝕋 ×
      List SetBasedNet.Side × List Bool) => T.1 = S.1 ∧ T.2.1 = S.2.1 ∧ T.2.2.1 = S.2.2.1 ∧
        T.2.2.2.2.1 = S.2.2.2.2 ∧ SetBasedNet.KeepsReached (ReluLayer.HoldsSide n L)
          (ReluLayer.chainReal n L) A b pc margin S.1 S.2.1 S.2.2.1 S.2.2.2.2 T.2.2.2.2.2)
      sets checked := by
    rw [← hck, List.forall₂_map_right_iff, List.forall₂_same]
    intro S hmem
    refine ⟨rfl, rfl, rfl, rfl,
      SetBasedNet.closeEmpty_keepsReached L gens slots (SetBasedNet.aux_excluded ?_)⟩
    split_ifs
    · exact SetBasedNet.aux_better (hS S hmem) _ fun p i z hz hσ =>
        SetBasedNet.aux_record (A p i) o.toAdamOptions 0 o.step hz hσ
    · exact hS S hmem
  -- what the slopes exclude after it is sound as well, box by box
  rw [List.forall₂_map_right_iff]
  refine SetBasedNet.aux_zipRight (Q := fun S (e : List Bool × List (Array 𝕋)) =>
    SetBasedNet.KeepsReached (ReluLayer.HoldsSide n L) (ReluLayer.chainReal n L) A b pc margin S.1
      S.2.1 S.2.2.1 S.2.2.2.2 e.1) hchecked ?_
  split_ifs
  · -- no slopes
    rw [List.forall₂_map_right_iff]
    exact hchecked.imp fun _ _ h => h.2.2.2.2
  · -- CROWN's slopes: the best of bounds that hold
    rw [List.forall₂_map_right_iff]
    refine SetBasedNet.aux_zipSelf hchecked fun S T hmem ⟨h1, h2, h3, h4, hk⟩ => ?_
    simp only [h1, h2, h3, h4]
    exact SetBasedNet.aux_crownSlopes (hS S hmem) hk
  · -- the zonotope's slopes
    refine SetBasedNet.aux_zonotopeSlopes ?_
    rw [List.forall₂_map_right_iff]
    exact hchecked

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
