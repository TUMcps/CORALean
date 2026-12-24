module

public import CORALean.NN.Operations.ActNetCrownBounding
public import CORALean.NN.Theorems.SetBasedNetExcludedKeepsReached
public import CORALean.NN.Theorems.SetBasedNetCrownExclusionsKeepsReached
public import CORALean.NN.Theorems.SetBasedNetBetterRowsLe
public import CORALean.NN.Theorems.ZonotopeContainsAtOfRadii
public import CORALean.NN.Theorems.CrownNetBackwardBoundLeFloat
public import CORALean.NN.Layers.Theorems.CrownReluLinesHold
public import CORALean.NN.Operations.ActNetRecord
public import CORALean.NN.Theorems.ActKindRelaxationEncloses
public import CORALean.NN.Theorems.ActNetLayerNetContainsAt
public import CORALean.ContSet.Conversion.Float.Theorems.ZonotopeIntervalContains

@[expose] public section

/-!
# CROWN's output bound of a chain with sigmoid or tanh excludes no reached polytope

On boxes whose lower bounds hold, `ActNet.crownBounding` raises them only by bounds that hold for
the real network, so it excludes no polytope that the network reaches.

## Inputs
* `n` – the inputs of the chain
* `k` – its outputs
* `N` – the chain
* `gens` – the input dimensions with a generator
* `A` – rows of the polytopes
* `b` – offsets of the rows
* `pc` – the case of each polytope
* `margin` – the margin
* `o` – `backward_bound` and the ascent's numbers

## Hypotheses
* none

## Conclusion
* the bounding keeps every reached polytope open
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {P K : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The recorded chain holds at the real network's values and computes it, at any slopes. -/
private theorem ActNet.aux_record {n k : ℕ} (N : ActNet 𝕋 n k) (X : Zonotope (Vec 𝕋 n))
    (α : List (Array 𝕋)) {β : ℕ → ℝ} {z : Vec ℝ n} (hβ : ∀ j, |β j| ≤ 1)
    (hz : X.ContainsAt (fun j => β j.1) z) : -- --- CONCL ---
    ∃ R : Real.CrownNet n k, (N.record X α).Images R ∧ R.Holds z ∧
      R.eval z = N.eval z := by -- --- PROOF ---
  induction N generalizing α β with
  | nil => exact ⟨.nil, .nil, trivial, rfl⟩
  | layer W b act rest ih =>
    -- the layer's output set holds the activation's value, for the rest of the chain
    have h := ActKind.relaxation_encloses (𝕋 := 𝕋) act
    obtain ⟨-, β₁, hβ₁, -, hmem⟩ :=
      ActNet.layerNet_containsAt W b act.relaxation act.apply h.1 h.2 X hβ hz
    have next := fun α' => ih (z := fun i => act.apply (∑ j, toReal (W i j) * z j + toReal (b i)))
      ((ActNet.layerNet W b act.relaxation).evaluateGraph X).materialise α' hβ₁
      (by rw [Zonotope.materialise_eq]; exact hmem)
    -- the interval of the set before the activation holds its input
    obtain ⟨-, γ, -, -, hpre⟩ := ActNet.layerNet_containsAt W b (none : Option (Relaxation 𝕋))
      id (fun _ h => (Option.some_ne_none _ h.symm).elim) (fun _ _ => rfl) X hβ hz
    have hbox := Zonotope.interval_contains _
      (Zonotope.mem_toSet_iff_containsAt.mpr ⟨_, hpre⟩)
    rw [← Interval.materialise_eq
      ((ActNet.layerNet W b none).evaluateGraph X).interval] at hbox
    simp only [ActNet.record, ActNet.eval]
    set I := ((ActNet.layerNet W b none).evaluateGraph X).interval.materialise with hIdef
    -- the two parallels of a line with an error around the activation
    have band : ∀ r : Relaxation 𝕋, act.relaxation = some r → ∀ (i) (t : ℝ),
        toReal (I.inf i) ≤ t → t ≤ toReal (I.sup i) →
        toReal (r.slope (I.inf i) (I.sup i)) * t + toReal ((r.box I).inf i) ≤ act.apply t ∧
          act.apply t ≤ toReal (r.slope (I.inf i) (I.sup i)) * t + toReal ((r.box I).sup i) := by
      intro r hr i t hl hu
      have h1 := abs_le.mp ((h.1 r hr).sound hl hu)
      have h2 := subDown_le_sub (r.offset (I.inf i) (I.sup i)) (r.error (I.inf i) (I.sup i))
      have h3 := add_le_addUp (r.offset (I.inf i) (I.sup i)) (r.error (I.inf i) (I.sup i))
      simp only [Relaxation.box]
      constructor <;> linarith [h1.1, h1.2]
    cases act with
    | identity =>
      -- no activation: the values pass as they are
      obtain ⟨R', hI, hH, hE⟩ := next α
      exact ⟨.linear _ _ R', .linear hI, hH, hE⟩
    | relu =>
      -- CROWN's lines hold at every slope
      obtain ⟨R', hI, hH, hE⟩ := next α.tail
      refine ⟨.linear _ _ (.act (fun _ => Real.relu) _ _ _ _ _ _ R'), .linear (.act _ hI),
        ⟨hbox, fun i t hl hu => ?_, hH⟩, hE⟩
      simp only [Vector.get, Vector.toArray_ofFn, Array.getElem_ofFn]
      exact crownReluLines_holds _ _ _ hl hu
    | sigmoid d =>
      obtain ⟨R', hI, hH, hE⟩ := next α.tail
      exact ⟨.linear _ _ (.act (fun _ => Real.sigmoid) _ _ _ _ _ _ R'), .linear (.act _ hI),
        ⟨hbox, band _ rfl, hH⟩, hE⟩
    | tanh d =>
      obtain ⟨R', hI, hH, hE⟩ := next α.tail
      exact ⟨.linear _ _ (.act (fun _ => Real.tanh) _ _ _ _ _ _ R'), .linear (.act _ hI),
        ⟨hbox, band _ rfl, hH⟩, hE⟩


-- =======================================  MAIN THEOREM  ======================================= --

theorem ActNet.crownBounding_keepsReached {n k : ℕ} (N : ActNet 𝕋 n k) (gens : List (Fin n))
    (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ) (margin : 𝕋)
    (o : SetBasedNet.SlopeOptions 𝕋) : -- --- CONCL ---
    (N.crownBounding gens A b pc margin o).KeepsReached (fun _ _ => True) N.eval A b pc
      margin := by -- --- PROOF ---
  intro sets hS
  simp only [ActNet.crownBounding]
  generalize (Vector.ofFn fun p : Fin P => _) = open'
  rw [List.forall₂_map_right_iff, List.forall₂_same]
  intro S hmem
  -- CROWN's bound at any slopes, through the record, which holds on the box
  have hcrown : ∀ (α : List (Array 𝕋)) p i (z : Vec ℝ n),
      (∀ j, |z j - toReal (S.1.get j)| ≤ toReal (S.2.1.get j)) →
      toReal ((N.record (Zonotope.ofRadii gens S.1 S.2.1) α).backwardBound (A p i)
        (fun j => S.1.get j) fun j => S.2.1.get j) ≤ ∑ j, toReal (A p i j) * N.eval z j := by
    intro α p i z hz
    obtain ⟨β, hβ, hX⟩ := Zonotope.containsAt_ofRadii gens S.1 S.2.1 hz
    obtain ⟨R, hI, hH, hE⟩ := ActNet.aux_record N _ α hβ hX
    rw [← hE]
    exact CrownNet.backwardBound_le hI (A p i) _ _ z hz hH
  -- the bounds after CROWN's, which hold
  have h1 : SetBasedNet.RowsHold (fun _ _ => True) N.eval A b (S.1, S.2.1, S.2.2.1,
      if o.backward then SetBasedNet.betterRows b open'.get (fun p i =>
        (N.record (Zonotope.ofRadii gens S.1 S.2.1) []).backwardBound (A p i)
          (fun j => S.1.get j) fun j => S.2.1.get j) S.2.2.2.1 else S.2.2.2.1, S.2.2.2.2) := by
    intro z hz hσ p i
    have h0 := hS S hmem z hz hσ p i
    split
    · exact SetBasedNet.betterRows_le b _ _ _ p i h0 fun _ => hcrown [] p i z hz
    · exact h0
  generalize (if o.backward then _ else S.2.2.2.1) = l1 at h1 ⊢
  have h2 := SetBasedNet.excluded_keepsReached (pc := pc) (margin := margin) h1
  split
  · exact h2
  · exact SetBasedNet.crownExclusions_keepsReached _ _ A b pc margin o _ _ _ _ _ h1 h2
      fun α p i z hz _ => hcrown α p i z hz

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
