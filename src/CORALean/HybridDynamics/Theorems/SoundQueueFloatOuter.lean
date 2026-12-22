module

public import CORALean.HybridDynamics.Definitions.EnclosesStays
public import CORALean.HybridDynamics.Operations.SoundQueueFloat
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The reach queue covers every run up to `tFinal`

If the visit of an entry covers its stays and jumps (`HybridSystem.EnclosesStays`), the queue covers
the runs: from a state of an entry at a time `s` of its interval, a run of the length `T` with
`s + T ≤ tFinal` ends in a window of a branch of its last location, and the window's times hold
`s + T`. By induction on the fuel: the runs from the entries that a visit adds are covered by the
rest of the loop. The horizon is covered to its end, no step before it is left out.

## Inputs
* `H` – hybrid system
* `dw` – whether the stays before a jump are positive
* `tFinal` – final time
* `visit` – rule that visits an entry
* `fuel` – number of visits at most
* `q` – queue
* `acc` – branches so far

## Hypotheses
* `hv` – the visit covers the stays and jumps of its entry

## Conclusion
* every run from an entry up to the final time ends in a set of a branch of its last location
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float SoundFloatArithmetic ContSetLike

variable {L S 𝕋 : Type} {n : ℕ} [ContSetLike S (Vec ℝ n)] [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =======================================  MAIN THEOREM  ======================================= --

/-- Every run from an entry of the queue, at a time of its interval, up to `tFinal`, ends in a
window of a branch of its last location, at a time of the window. -/
theorem HybridSystem.soundQueueFloat_outer (H : HybridSystem L n) {dw : Bool} {tFinal : 𝕋}
    {visit : HybridVisit L S 𝕋} (hv : H.EnclosesStays dw tFinal visit) (fuel : ℕ)
    (q : List (HybridEntry L S 𝕋)) (acc : List (HybridSoundBranch L S 𝕋)) : -- --- CONCL ---
    ∀ out ∈ soundQueueFloat visit fuel q acc, (∃ rest, out = acc ++ rest) ∧
      ∀ p ∈ q, ∀ s ∈ Set.Icc (toReal p.tlo) (toReal p.thi), ∀ (T : ℝ) (ℓ' : L) (x y : Vec ℝ n),
        H.IsRunAt dw T p.loc x ℓ' y → x ∈ toSet p.set → s + T ≤ toReal tFinal →
        ∃ b ∈ out, b.loc = ℓ' ∧ ∃ w ∈ b.windows, y ∈ toSet w.set ∧
          s + T ∈ Set.Icc (toReal w.tlo) (toReal w.thi) := by -- --- PROOF ---
  induction fuel generalizing q acc with
  | zero =>
    intro out h
    cases q with
    | nil =>
      simp only [soundQueueFloat, Option.mem_def, Option.some.injEq] at h
      exact ⟨⟨[], by simp [h]⟩, by simp⟩
    | cons p q => simp [soundQueueFloat] at h
  | succ f ih =>
    intro out h
    cases q with
    | nil =>
      simp only [soundQueueFloat, Option.mem_def, Option.some.injEq] at h
      exact ⟨⟨[], by simp [h]⟩, by simp⟩
    | cons p q =>
      -- the visit of the front, then the rest of the queue
      rw [Option.mem_def, soundQueueFloat] at h
      obtain ⟨⟨ws, es⟩, hvis, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨rest, hout⟩, hcov⟩ := ih _ _ out h
      refine ⟨⟨⟨p.loc, p.parent, ws⟩ :: rest, by simpa using hout⟩, ?_⟩
      intro p' hp' s hs T ℓ' x y run hx hT
      rcases List.mem_cons.mp hp' with rfl | hq
      swap
      · exact hcov p' (List.mem_append_left _ hq) s hs T ℓ' x y run hx hT
      -- the branch of the visit is in the answer
      have hbr : (⟨p'.loc, p'.parent, ws⟩ : HybridSoundBranch L S 𝕋) ∈ out := by simp [hout]
      -- nothing is spent by the rest of a run, so the stay ends by the horizon too
      have hnonneg : ∀ {T : ℝ} {ℓ ℓ' : L} {x y : Vec ℝ n}, H.IsRunAt dw T ℓ x ℓ' y → 0 ≤ T := by
        intro T ℓ ℓ' x y r
        induction r with
        | stay _ hτ => exact hτ
        | jump _ hτ _ _ _ ih => exact add_nonneg hτ ih
      cases run with
      | stay hstay hτ =>
        obtain ⟨⟨w, hw, hyw, htw⟩, -⟩ := hv _ _ _ hvis s hs _ _ hstay hτ hx hT
        exact ⟨_, hbr, rfl, w, hw, hyw, htw⟩
      | @jump _ ℓ₁ _ τ t x _ _ hstay hτ hdw hjump rest =>
        have ht := hnonneg rest
        obtain ⟨-, hj⟩ := hv _ _ _ hvis s hs _ _ hstay hτ hx (by linarith)
        obtain ⟨c, hc, hcloc, hyc, hcs⟩ := hj ℓ₁ _ hdw hjump
        obtain ⟨b, hb, hbl, w, hw, hyw, htw⟩ := hcov c (List.mem_append_right _ hc) (s + τ) hcs t ℓ'
          _ _ (by rw [hcloc]; exact rest) hyc (by linarith)
        exact ⟨b, hb, hbl, w, hw, hyw, by rwa [add_assoc] at htw⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
