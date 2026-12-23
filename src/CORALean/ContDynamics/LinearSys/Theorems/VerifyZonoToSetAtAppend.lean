module

public import CORALean.ContDynamics.LinearSys.Definitions.Basic

@[expose] public section

/-!
# Fewer given coefficients describe a larger set

The points of a zonotope with a box at first coefficients `b ++ b'` in `[-1, 1]` are points at `b`;
with `b = []` they are points of the zonotope, `LinearSys.VerifyZono.toSet` being the set at no
given coefficient.

## Inputs
* `Z` – float zonotope with a box
* `b` – first coefficients
* `b'` – further coefficients

## Hypotheses
* `hb` – the further coefficients are in `[-1, 1]`

## Conclusion
* the set at `b ++ b'` lies in the set at `b`
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {q : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- Given coefficients in `[-1, 1]` are some. -/
private theorem LinearSys.aux_genAt_subset {b : List ℝ} (hb : ∀ β ∈ b, |β| ≤ 1) : -- --- CONCL ---
    ∀ G : List (Vec ℝ q),
      LinearSys.verifyZonoGenAt b G ⊆ LinearSys.verifyZonoGenSet G := by -- --- PROOF ---
  induction b with
  | nil => exact fun G x hx => hx
  | cons β b ih =>
    intro G x hx
    cases G with
    | nil => exact absurd hx (Set.notMem_empty x)
    | cons g G =>
      obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨β, hb β (by simp), y, ih (fun γ h => hb γ (by simp [h])) G hy, rfl⟩


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearSys.VerifyZono.toSetAt_append_subset (Z : LinearSys.VerifyZono 𝕋 q) (b : List ℝ)
    {b' : List ℝ} (hb : ∀ β ∈ b', |β| ≤ 1) : -- --- CONCL ---
    Z.toSetAt (b ++ b') ⊆ Z.toSetAt b := by -- --- PROOF ---
  -- the generators' part, the center and the box kept
  have h : ∀ G : List (Vec ℝ q),
      LinearSys.verifyZonoGenAt (b ++ b') G ⊆ LinearSys.verifyZonoGenAt b G := by
    induction b with
    | nil => exact LinearSys.aux_genAt_subset hb
    | cons β b ih =>
      intro G x hx
      cases G with
      | nil => exact absurd hx (Set.notMem_empty x)
      | cons g G =>
        obtain ⟨y, hy, rfl⟩ := hx
        exact ⟨y, ih G hy, rfl⟩
  rintro x ⟨y, hy, e, he, rfl⟩
  exact ⟨y, h _ hy, e, he, rfl⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
