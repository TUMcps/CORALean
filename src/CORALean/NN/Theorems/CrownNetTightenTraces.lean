module

public import CORALean.NN.Operations.CrownNetTighten
public import CORALean.NN.Theorems.CrownNetWindowBoundsHolds
public import CORALean.NN.Theorems.CrownNetAlphaBoundLe

@[expose] public section

/-!
# CROWN's bounds of the layers' inputs hold

Layer by layer: the inputs' bounds cut so far hold, so the layers before trace the real network and
CROWN's bounds of the unit rows hold of the next inputs (`CrownNet.alphaBound_le`).

## Inputs
* `F` – the chain
* `x₀` – the box's center
* `r` – the box's radius
* `o` – Adam's numbers
* `steps` – the steps of the ascent
* `step` – Adam's step
* `windows` – whether each neuron is bounded on its window
* `x` – a point of the box
* `y` – its output

## Hypotheses
* `hx` – the point lies in the box
* `h` – the chain traces `x` to `y`

## Conclusion
* the chain with the bounds cut traces `x` to `y`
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

/-- A chain and then another trace through the value between them. -/
private theorem CrownNet.aux_append {n m k : ℕ} (F : CrownNet 𝕋 n m) (G : CrownNet 𝕋 m k)
    {x : Vec ℝ n} {z : Vec ℝ m} {y : Vec ℝ k} (hF : F.Traces x z)
    (hG : G.Traces z y) : -- --- CONCL ---
    (F.step_append G).Traces x y := by -- --- PROOF ---
  induction F with
  | nil => exact hF ▸ hG
  | linear W b rest ih => exact ih G hF hG
  | split m rest ih => exact ih G hF hG
  | act p l u sl bl su bu rest ih => exact ⟨hF.1, ih G hF.2 hG⟩

/-- The unit row's value. -/
private theorem CrownNet.aux_unit (a : 𝕋) {m : ℕ} (i : Fin m) (z : Vec ℝ m) :
    ∑ j, toReal (CrownNet.step_unit a i j) * z j = toReal a * z i := by
  rw [Finset.sum_eq_single i (fun j _ hj => ?_) (fun h => absurd (Finset.mem_univ _) h)]
  · simp [CrownNet.step_unit]
  · simp [CrownNet.step_unit, hj, toReal_zero]

/-- The bounds of a neuron's window hold of it. -/
private theorem CrownNet.aux_window {x₀ r : Vec 𝕋 n} {o : SetBasedNet.AdamOptions 𝕋} {steps : ℕ}
    {step : 𝕋} {x : Vec ℝ n} (hx : ∀ j, |x j - toReal (x₀ j)| ≤ toReal (r j)) {m : ℕ}
    {pre : CrownNet 𝕋 n m} {z : Vec ℝ m} (hpre : pre.Traces x z) (i : Fin m) {B : 𝕋 × 𝕋}
    (hB : CrownNet.step_window x₀ r o steps step pre i = some B) : -- --- CONCL ---
    toReal B.1 ≤ z i ∧ z i ≤ toReal B.2 := by -- --- PROOF ---
  obtain ⟨L, hL, hf⟩ := Option.bind_eq_some_iff.mp hB
  obtain ⟨⟨a, b⟩, hb, rfl⟩ := Option.map_eq_some_iff.mp hf
  have ha : a = some i.val := by simpa using List.find?_some hb
  subst ha
  exact pre.windowBounds_holds x₀ r o steps step _ _ hx hpre L hL i b.1 b.2
    (List.mem_of_find?_eq_some hb)

/-- The cut bounds hold where the bounds do. -/
private theorem CrownNet.aux_cut {x₀ r : Vec 𝕋 n} {o : SetBasedNet.AdamOptions 𝕋} {steps : ℕ}
    {step : 𝕋} {x : Vec ℝ n} (hx : ∀ j, |x j - toReal (x₀ j)| ≤ toReal (r j)) (windows : Bool)
    {m : ℕ} {pre : CrownNet 𝕋 n m} {p : Fin m → Bool} {l u : Vec 𝕋 m} {z : Vec ℝ m}
    (hpre : pre.Traces x z)
    (hz : ∀ i, toReal (l i) ≤ z i ∧ z i ≤ toReal (u i)) (i : Fin m) : -- --- CONCL ---
    let B := (CrownNet.step_cut x₀ r o steps step windows pre p l u).get i
    toReal B.1 ≤ z i ∧ z i ≤ toReal B.2 := by -- --- PROOF ---
  have h1 := pre.alphaBound_le (CrownNet.step_unit one i) x₀ r o steps step hx hpre
  have h2 := pre.alphaBound_le (CrownNet.step_unit (neg one) i) x₀ r o steps step hx hpre
  rw [CrownNet.aux_unit, toReal_one, one_mul] at h1
  rw [CrownNet.aux_unit, toReal_neg, toReal_one, neg_one_mul] at h2
  rw [CrownNet.step_cut, CrownNet.aux_get_ofFn]
  dsimp only
  -- the two bounds, of the window or of the whole layers
  have hB : ∀ B : 𝕋 × 𝕋, (match if windows then
        CrownNet.step_window x₀ r o steps step pre i else none with
      | some b => (CrownNet.step_finite b.1 (l i), CrownNet.step_finite b.2 (u i))
      | none => (pre.alphaBound (CrownNet.step_unit one i) x₀ r o steps step,
        neg (pre.alphaBound (CrownNet.step_unit (neg one) i) x₀ r o steps step))) = B →
      toReal B.1 ≤ z i ∧ z i ≤ toReal B.2 := by
    rintro B rfl
    split
    · rename_i b hb
      cases windows
      · simp at hb
      · have hw := CrownNet.aux_window hx hpre i hb
        -- a side that is not finite keeps the bound before
        constructor <;> dsimp only [CrownNet.step_finite] <;> split
        exacts [hw.1, (hz i).1, hw.2, (hz i).2]
    · exact ⟨h1, by rw [toReal_neg]; linarith⟩
  obtain ⟨hlo, hup⟩ := hB _ rfl
  -- a neuron that crosses zero takes them, where they are not empty
  refine iteInduction (motive := fun v : 𝕋 × 𝕋 => toReal v.1 ≤ z i ∧ z i ≤ toReal v.2)
    (fun _ => iteInduction (motive := fun v : 𝕋 × 𝕋 => toReal v.1 ≤ z i ∧ z i ≤ toReal v.2)
      (fun _ => ?_) fun _ => hz i) fun _ => hz i
  simp only [toReal_maximum, toReal_minimum]
  exact ⟨max_le (hz i).1 hlo, le_min (hz i).2 hup⟩

/-- The layers after `pre`, their bounds cut, trace what they traced. -/
private theorem CrownNet.aux_layers {x₀ r : Vec 𝕋 n} {o : SetBasedNet.AdamOptions 𝕋} {steps : ℕ}
    {step : 𝕋} {x : Vec ℝ n} (hx : ∀ j, |x j - toReal (x₀ j)| ≤ toReal (r j)) {m k : ℕ}
    (windows : Bool) (F : CrownNet 𝕋 m k) (earlier : Bool) (pre : CrownNet 𝕋 n m) {z : Vec ℝ m}
    {y : Vec ℝ k}
    (hpre : pre.Traces x z) (h : F.Traces z y) : -- --- CONCL ---
    (CrownNet.step_layers x₀ r o steps step windows earlier pre F).Traces z y := by -- --- PROOF ---
  induction F generalizing earlier with
  | nil => exact h
  | linear W b rest ih =>
    exact ih earlier _ (CrownNet.aux_append pre (.linear W b .nil) hpre rfl) h
  | split m rest ih => exact ih earlier pre hpre h
  | act p l u sl bl su bu rest ih =>
    -- the layer's bounds hold, cut or not
    have hI : ∀ i, toReal ((if earlier then CrownNet.step_cut x₀ r o steps step windows pre p l u
        else
          Vector.ofFn fun i => (l i, u i)).get i).1 ≤ z i ∧
        z i ≤ toReal ((if earlier then CrownNet.step_cut x₀ r o steps step windows pre p l u else
          Vector.ofFn fun i => (l i, u i)).get i).2 := by
      intro i
      cases earlier
      · simp only [Bool.false_eq_true, if_false, CrownNet.aux_get_ofFn]
        exact h.1 i
      · simp only [if_true]
        exact CrownNet.aux_cut hx windows hpre h.1 i
    exact ⟨hI, ih true _ (CrownNet.aux_append pre (.act _ _ _ _ _ _ _ .nil) hpre ⟨hI, rfl⟩) h.2⟩


-- =======================================  MAIN THEOREM  ======================================= --

theorem CrownNet.tighten_traces (F : CrownNet 𝕋 n k) (x₀ r : Vec 𝕋 n)
    (o : SetBasedNet.AdamOptions 𝕋) (steps : ℕ) (step : 𝕋) (windows : Bool) {x : Vec ℝ n}
    {y : Vec ℝ k} (hx : ∀ j, |x j - toReal (x₀ j)| ≤ toReal (r j)) (h : F.Traces x y) :
    (F.tighten x₀ r o steps step windows).Traces x y :=
  CrownNet.aux_layers hx windows F false .nil rfl h

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
