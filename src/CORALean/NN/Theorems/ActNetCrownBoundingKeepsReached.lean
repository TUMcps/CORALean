module

public import CORALean.NN.Operations.ActNetCrownBounding
public import CORALean.NN.Theorems.SetBasedNetExcludedEqFalse
public import CORALean.NN.Theorems.SetBasedNetBetterRowsLe
public import CORALean.NN.Theorems.ZonotopeContainsAtOfRadii
public import CORALean.NN.Theorems.CrownNetBackwardBoundLeFloat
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

/-- The recorded chain holds at the real network's values and computes it. -/
private theorem ActNet.aux_record {n k : ℕ} (N : ActNet 𝕋 n k) (X : Zonotope (Vec 𝕋 n)) {β : ℕ → ℝ}
    {z : Vec ℝ n} (hβ : ∀ j, |β j| ≤ 1)
    (hz : X.ContainsAt (fun j => β j.1) z) : -- --- CONCL ---
    ∃ R : Real.CrownNet n k, (N.record X).Images R ∧ R.Holds z ∧
      R.eval z = N.eval z := by -- --- PROOF ---
  induction N generalizing β with
  | nil => exact ⟨.nil, .nil, trivial, rfl⟩
  | layer W b act rest ih =>
    -- the layer's output set holds the activation's value, for the rest of the chain
    have h := ActKind.relaxation_encloses (𝕋 := 𝕋) act
    obtain ⟨-, β₁, hβ₁, -, hmem⟩ :=
      ActNet.layerNet_containsAt W b act.relaxation act.apply h.1 h.2 X hβ hz
    obtain ⟨R', hI, hH, hE⟩ :=
      ih (z := fun i => act.apply (∑ j, toReal (W i j) * z j + toReal (b i)))
      ((ActNet.layerNet W b act.relaxation).evaluateGraph X).materialise hβ₁
      (by rw [Zonotope.materialise_eq]; exact hmem)
    simp only [ActNet.record, ActNet.eval]
    cases hR : act.relaxation (𝕋 := 𝕋) with
    | none =>
      -- no activation: the values pass as they are
      have hid : (fun i => act.apply (∑ j, toReal (W i j) * z j + toReal (b i))) =
          fun i => ∑ j, toReal (W i j) * z j + toReal (b i) := funext fun i => h.2 hR _
      rw [hR] at hI
      rw [hid] at hH hE ⊢
      exact ⟨.linear _ _ R', .linear hI, hH, hE⟩
    | some r =>
      rw [hR] at hI
      -- the interval of the set before the activation holds its input
      obtain ⟨-, γ, -, -, hpre⟩ := ActNet.layerNet_containsAt W b (none : Option (Relaxation 𝕋))
        id (fun _ h => (Option.some_ne_none _ h.symm).elim) (fun _ _ => rfl) X hβ hz
      have hbox := Zonotope.interval_contains _
        (Zonotope.mem_toSet_iff_containsAt.mpr ⟨_, hpre⟩)
      rw [← Interval.materialise_eq
        ((ActNet.layerNet W b none).evaluateGraph X).interval] at hbox
      refine ⟨.linear _ _ (.act (fun _ => act.apply) _ _ _ _ _ _ R'), .linear (.act _ hI),
        ⟨hbox, fun i t hl hu => ?_, hH⟩, hE⟩
      -- the two lines around the activation
      set I := ((ActNet.layerNet W b none).evaluateGraph X).interval.materialise
      have h1 := abs_le.mp ((h.1 r hR).sound hl hu)
      have h2 := subDown_le_sub (r.offset (I.inf i) (I.sup i)) (r.error (I.inf i) (I.sup i))
      have h3 := add_le_addUp (r.offset (I.inf i) (I.sup i)) (r.error (I.inf i) (I.sup i))
      simp only [Relaxation.box]
      constructor <;> linarith [h1.1, h1.2]


-- =======================================  MAIN THEOREM  ======================================= --

theorem ActNet.crownBounding_keepsReached {n k : ℕ} (N : ActNet 𝕋 n k) (gens : List (Fin n))
    (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ)
    (margin : 𝕋) : -- --- CONCL ---
    (N.crownBounding gens A b pc margin).KeepsReached (fun _ _ => True) N.eval A b pc
      margin := by -- --- PROOF ---
  intro sets hS
  simp only [ActNet.crownBounding]
  rw [List.forall₂_map_right_iff, List.forall₂_same]
  intro S hmem z hz hσ p hpc hbad
  refine SetBasedNet.excluded_eq_false margin pc _ hpc fun i => ?_
  refine (SetBasedNet.betterRows_le b _ _ _ p i (hS S hmem z hz hσ p i) fun _ => ?_).trans (hbad i)
  -- CROWN's bound through the record, which holds at `z`
  obtain ⟨β, hβ, hX⟩ := Zonotope.containsAt_ofRadii gens S.1 S.2.1 hz
  obtain ⟨R, hI, hH, hE⟩ := ActNet.aux_record N _ hβ hX
  rw [← hE]
  exact CrownNet.backwardBound_le hI (A p i) _ _ z hz hH

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
