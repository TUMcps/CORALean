module

public import CORALean.ContDynamics.LinearSys.Definitions.IsVerifyZonoInvariant
public import CORALean.ContDynamics.LinearSys.Operations.StandardReduceFloat
public import CORALean.ContDynamics.LinearSys.Theorems.VerifyBoxOutFloat

@[expose] public section

/-!
# The reduction between the steps keeps the enclosure

The box holds the generators that leave (`LinearSys.mem_verifyBoxOutFloat`), so a state that
encloses the system still does after `LinearSys.standardReduceFloat`, whatever the count is.

## Inputs
* `sys` – linear system
* `s` – scales of the errors
* `c₀` – center of the initial set
* `u₀` – constant input
* `G₀` – generators of the initial set
* `V` – varying input set
* `t` – time of the state
* `st` – float state
* `count` – number of generators at most

## Hypotheses
* `hinv` – the state encloses the system at `t`

## Conclusion
* the reduced state encloses it too
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic Matrix NormedSpace

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

/-- The reduction keeps the enclosure: the generators that leave are held by the box. -/
theorem LinearSys.standardReduceFloat_sound (sys : LinearSys 𝕋 n) {s c₀ u₀ : Vec ℝ n}
    {G₀ : Mat ℝ n m}
    {V : Set (Vec ℝ n)} {t : ℝ} {st : LinearSys.VerifyZonoState 𝕋 n m} (count : ℕ)
    (hinv : sys.IsVerifyZonoInvariant s c₀ G₀ u₀ V t st) : -- --- CONCL ---
    sys.IsVerifyZonoInvariant s c₀ G₀ u₀ V t
      (LinearSys.standardReduceFloat count st) := by -- --- PROOF ---
  obtain ⟨ht, hh, hφ, hρ, hz, hΦ, hP⟩ := hinv
  refine ⟨ht, hh, hφ, hρ, hz, hΦ, fun y hy => ?_⟩
  obtain ⟨y', hy', e₁, e₂, he₁, he₂, rfl⟩ := hP y hy
  -- the flagged list has the generators of the state
  unfold LinearSys.standardReduceFloat
  dsimp only
  set out := ((List.range st.P.length).mergeSort fun i j =>
    le ((st.P.map LinearSys.verifyGirardFloat).getD i zero)
      ((st.P.map LinearSys.verifyGirardFloat).getD j zero)).take (st.P.length - count)
  set F := st.P.zipIdx.map fun g => (g.1, !out.contains g.2) with hF
  have hF1 : F.map Prod.fst = st.P := by
    rw [hF, List.map_map]
    exact List.zipIdx_map_fst 0 st.P
  obtain ⟨y₁, hy₁, e, he, heq⟩ :=
    LinearSys.mem_verifyBoxOutFloat F st.b (by rw [hF1]; exact hy') he₁
  exact ⟨y₁, hy₁, e, e₂, he, he₂, by rw [heq]⟩


end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
