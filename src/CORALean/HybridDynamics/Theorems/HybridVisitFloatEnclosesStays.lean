module

public import CORALean.Global.Float.SoundFloatArithmetic
public import CORALean.HybridDynamics.Definitions.EnclosesStays
public import CORALean.HybridDynamics.Definitions.HybridSystem
public import CORALean.HybridDynamics.Operations.HybridVisitFloat
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# `hybridVisitFloat` covers the stays of its location and their jumps

A stay is a flow inside the invariant, so the tube holds it at every time, and its end is in the
window of its last step; the jumps are asked for from that window. The time of the run is the time
of the entry plus that of the stay, bound by bound.

## Inputs
* `Hs` – hybrid system
* `Flow` – flows of a location
* `inv` – invariant of a location
* `tube` – windows of a stay of a location
* `jumps` – jumps out of a location
* `Δt` – step size of a location
* `dw` – whether the stays before a jump are positive
* `tFinal` – final time

## Hypotheses
* `hstay` – a stay is a flow inside the invariant
* `htube` – the windows are a tube of the flows
* `hjumps` – the jumps hold every jump of a stay that ends in one of the windows

## Conclusion
* the visits cover the stays of the system and their jumps
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float CORALean.Float.FloatOps CORALean.Float.SoundFloatArithmetic ContSetLike

variable {L S 𝕋 : Type} {n : ℕ} [ContSetLike S (Vec ℝ n)] [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]
  [ToRat 𝕋]


-- =======================================  MAIN THEOREM  ======================================= --

/-- The visits cover the stays and their jumps, for sound tubes and jumps. -/
theorem hybridVisitFloat_enclosesStays (Hs : HybridSystem L n)
    {Flow : L → ℝ → (ℝ → Vec ℝ n) → Prop} {inv : L → Set (Vec ℝ n)}
    {tube : L → 𝕋 → S → ℕ → Option (List (FlowWindow S 𝕋))}
    {jumps : L → S → List (FlowWindow S 𝕋) → Option (List (L × S × 𝕋 × 𝕋))} {Δt : L → 𝕋}
    {dw : Bool} {tFinal : 𝕋}
    (hstay : ∀ ℓ τ x, Hs.IsStay ℓ τ x → Flow ℓ τ x ∧ ∀ t ∈ Set.Icc 0 τ, x t ∈ inv ℓ)
    (htube : ∀ ℓ H X₀ fuel, ∀ ws ∈ tube ℓ H X₀ fuel,
      IsFlowTube (Flow ℓ) (inv ℓ) (toReal H) (toSet X₀) ws)
    (hjumps : ∀ ℓ H X₀ ws B, IsFlowTubeAt (Flow ℓ) (inv ℓ) H (toSet X₀) 0 ws B →
      ∀ τ x, Hs.IsStay ℓ τ x → 0 ≤ τ → x 0 ∈ toSet X₀ → τ ≤ H → (dw = true → 0 < τ) →
      ∀ i, i < ws.length → τ ∈ Set.Icc (B i) (B (i + 1)) → ∀ ℓ' y, Hs.IsJump ℓ (x τ) ℓ' y →
      ∀ js ∈ jumps ℓ X₀ ws, ∃ j ∈ js, j.1 = ℓ' ∧ y ∈ toSet j.2.1 ∧
        τ ∈ Set.Icc (toReal j.2.2.1) (toReal j.2.2.2)) : -- --- CONCL ---
    Hs.EnclosesStays dw tFinal fun idx p =>
      hybridVisitFloat (tube p.loc) (jumps p.loc) tFinal (Δt p.loc) idx p := by -- --- PROOF ---
  intro idx p r h s hs τ x hst hτ h₀ hsτ
  replace h : hybridVisitFloat (tube p.loc) (jumps p.loc) tFinal (Δt p.loc) idx p = some r := h
  unfold hybridVisitFloat at h
  split_ifs at h with hafter
  · -- an entry after the final time has no stay
    have := toReal_lt_of_ltStrict hafter
    linarith [hs.1]
  dsimp only at h
  split at h
  · simp at h
  rename_i ws hws
  obtain ⟨js, hjs, hr⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hlen, B, hB⟩ := htube p.loc _ _ _ ws hws
  obtain ⟨hflow, hinv⟩ := hstay _ τ x hst
  have hτH : τ ≤ toReal (subUp tFinal p.tlo) := by
    have := sub_le_subUp tFinal p.tlo
    linarith [hs.1]
  -- the end of the stay is in the window `i`
  obtain ⟨i, hi, hiB⟩ : ∃ i, ∃ _ : i < ws.length, τ ∈ Set.Icc (B i) (B (i + 1)) := by
    rcases hτ.eq_or_lt with h0 | h0
    · refine ⟨0, hlen, ?_, ?_⟩
      · rw [hB.start, h0]
      · rw [← h0, ← hB.start]; exact hB.mono (Nat.zero_le _)
    · obtain ⟨i, hi, hiB⟩ := hB.cover τ x hflow h₀ h0 hτH hinv
      exact ⟨i, hi, hiB⟩
  obtain ⟨t1, -, -, t4⟩ := hB.times i hi
  have a1 := addDown_le_add p.tlo ws[i].startDown
  have a2 := add_le_addUp p.thi ws[i].stopUp
  have a3 := t4 τ hiB.2 hτH
  rw [← hr]
  refine ⟨⟨_, List.mem_map_of_mem (List.getElem_mem hi), hB.over i hi τ x hflow h₀ τ hiB le_rfl,
    a1.trans (add_le_add hs.1 (t1.trans hiB.1)), (add_le_add hs.2 a3).trans a2⟩, ?_⟩
  -- a jump from there
  intro ℓ' y hdw hj
  obtain ⟨j, hj, hj1, hj2, hj3⟩ :=
    hjumps p.loc _ p.set ws B hB τ x hst hτ h₀ hτH hdw i hi hiB ℓ' y hj js hjs
  exact ⟨_, List.mem_map_of_mem hj, hj1, hj2,
    (addDown_le_add p.tlo j.2.2.1).trans (add_le_add hs.1 hj3.1),
    (add_le_add hs.2 hj3.2).trans (add_le_addUp p.thi j.2.2.2)⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
