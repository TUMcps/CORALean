module

public import CORALean.NN.Operations.ActNetEnclosures
public import CORALean.NN.Definitions.SetBasedNetEnclosesSharing
public import CORALean.NN.Operations.ActNetEnclose
public import CORALean.NN.Theorems.ActKindRelaxationEncloses
public import CORALean.NN.Theorems.ActNetLayerNetContainsAt

@[expose] public section

/-!
# The enclosures of a chain with an activation per layer enclose its real network

`ActNet.enclosures` satisfies what `SetBasedNet.verify_verified` asks: the zonotopes hold the real
network's output at the input's weights, there are no rows on the factors, and no neuron is split,
so every side holds.

## Inputs
* `n` – the inputs of the chain
* `k` – its outputs
* `N` – the chain
* `gens` – the input dimensions with a generator
* `splits` – the splits of an open box

## Hypotheses
* none

## Conclusion
* the enclosures enclose `ActNet.eval N`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The chain's zonotope holds the real output and keeps the input's weights. -/
private theorem ActNet.aux_enclosesSharing {n k : ℕ} (N : ActNet 𝕋 n k) : -- --- CONCL ---
    SetBasedNet.EnclosesSharing (fun _ => True) N.enclose N.eval := by -- --- PROOF ---
  induction N with
  | nil => exact fun X β z hβ hz _ => ⟨le_rfl, β, hβ, fun _ _ => rfl, hz⟩
  | layer W b act rest ih =>
    intro X β z hβ hz _
    -- the layer keeps the weights
    have h := ActKind.relaxation_encloses (𝕋 := 𝕋) act
    obtain ⟨hh, β₁, hβ₁, hag, hmem⟩ :=
      ActNet.layerNet_containsAt W b act.relaxation act.apply h.1 h.2 X hβ hz
    have hmem' : ((ActNet.layerNet W b act.relaxation).evaluateGraph X).materialise.ContainsAt
        (fun j => β₁ j.1) (fun i => act.apply (∑ j, toReal (W i j) * z j + toReal (b i))) := by
      rw [Zonotope.materialise_eq]
      exact hmem
    -- then the rest does
    obtain ⟨hh', β', hβ', hag', hres⟩ := ih _ β₁ _ hβ₁ hmem' trivial
    have hle : X.h ≤ ((ActNet.layerNet W b act.relaxation).evaluateGraph X).materialise.h := by
      rw [Zonotope.materialise_eq]
      exact hh
    exact ⟨hle.trans hh', β', hβ', fun j hj => by rw [hag' j (lt_of_lt_of_le hj hle), hag j hj],
      hres⟩


-- =======================================  MAIN THEOREM  ======================================= --

theorem ActNet.enclosures_encloses {n k : ℕ} (N : ActNet 𝕋 n k) (gens : List (Fin n))
    (splits : SetBasedNet.SplitChoice 𝕋 n k) : -- --- CONCL ---
    (N.enclosures gens splits).Encloses (fun _ _ => True) N.eval := by -- --- PROOF ---
  have h := ActNet.aux_enclosesSharing N
  refine ⟨fun _ X β z hβ hz _ => h X β z hβ hz trivial, fun _ _ _ => Or.inl trivial,
    fun _ _ _ _ τ X β z hβ hz _ => ?_⟩
  obtain ⟨hh, β', hβ', hag, hmem⟩ := h X β z hβ hz trivial
  refine ⟨hh, β', hβ', hag, hmem, fun R hR => ?_⟩
  -- the rows of the sides are empty: `0 ≤ 0`
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp hR
  simp [ActNet.enclosures, toReal_zero]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
