module

public import CORALean.NN.Definitions.CrownChainTraces
public import CORALean.NN.Operations.CrownNetActLayer
public import CORALean.NN.Theorems.CrownNetBackwardRowLeast
public import CORALean.NN.Layers.Theorems.CrownReluLinesHold

@[expose] public section

/-!
# A row through the lines of one layer is a lower bound

`CrownNet.backwardRow_least` for `CrownNet.actLayer`: a ReLU lies between CROWN's lines
(`crownReluLines_holds`), and what a relaxation encloses between its two parallels.

## Inputs
* `p` – the entries carried on
* `R` – the relaxation, none for a ReLU
* `l` – the lower bounds of the inputs
* `u` – the upper bounds of the inputs
* `α` – the lower slopes of the crossing ReLUs
* `σ` – the activation
* `ρ` – the row on the outputs
* `x` – the layer's inputs

## Hypotheses
* `hR` – the relaxation encloses `σ` on the bounds
* `hρ` – the row's gap is not negative
* `hx` – the inputs lie in their bounds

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

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem CrownNet.actLayer_least (p : Fin n → Bool) (R : Option (Relaxation 𝕋))
    (l u : Vec 𝕋 n) (α : Array 𝕋) {σ : ℝ → ℝ} (hR : CrownChain.LinesHold p R σ l u)
      (ρ : CrownRow 𝕋 n)
    (hρ : ∀ j, 0 ≤ toReal (ρ.gap j)) {x : Vec ℝ n}
    (hx : ∀ i, toReal (l i) ≤ x i ∧ x i ≤ toReal (u i)) : -- --- CONCL ---
    (∀ j, 0 ≤ toReal (((CrownNet.actLayer p R l u α).backwardRow ρ).gap j)) ∧
      ((CrownNet.actLayer p R l u α).backwardRow ρ).least x ≤ ρ.least
        (CrownChain.mapUnless p σ x) := by -- --- PROOF ---
  have get : ∀ {N : ℕ} {β : Type} (f : Fin N → β) (k : Fin N), (Vector.ofFn f).get k = f k :=
    fun f k => by rw [Vector.get]; simp
  have h := CrownNet.backwardRow_least (F := CrownNet.actLayer p R l u α)
    (.act (fun i t => if p i then t else σ t) .nil) ρ hρ x ⟨hx, fun i t hl hu => ?_, trivial⟩
  · exact h
  -- the lines, carried or not
  · simp only [get]
    cases hp : p i
    · cases R with
      | none =>
        have := crownReluLines_holds α[i.val]? (l i) (u i) hl hu
        have hσ : σ = Real.relu := hR
        simpa [crownNeuronLines, hσ] using this
      | some R =>
        have := hR i hp (l i) (u i) t le_rfl le_rfl hl hu
        have h1 := subDown_le_sub (R.offset (l i) (u i)) (R.error (l i) (u i))
        have h2 := add_le_addUp (R.offset (l i) (u i)) (R.error (l i) (u i))
        rw [abs_le] at this
        simp only [Bool.false_eq_true, if_false]
        constructor <;> linarith [this.1, this.2]
    · cases R <;> simp [crownNeuronLines, toReal_one, toReal_zero]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
