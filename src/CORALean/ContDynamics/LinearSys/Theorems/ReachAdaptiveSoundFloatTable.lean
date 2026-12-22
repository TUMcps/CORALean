module

public import CORALean.ContDynamics.LinearSys.Operations.ReachAdaptiveSoundFloat

@[expose] public section

/-!
# A level read from the table of the sound adaptive reach

The table holds the level `i ≤ N` as a delayed `LinearSys.verifyZonoLevelFloat` of `T / 2^i`, so
that it is computed once, when it is first read; what is read is that level's enclosures.

## Inputs
* `A` – float system matrix
* `s` – float scales
* `u₀` – float box of the constant input
* `MU` – float box of the generators of the input
* `speed` – whether the curvature of a step is bounded from the speed `A x + u`
* `T` – horizon
* `N` – finest level
* `i` – the level read
* `L` – what was read

## Hypotheses
* `h` – the table returned `L` at `i`

## Conclusion
* `i ≤ N`, and `L` is the level of the step size `T / 2^i`
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n p : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearSys.adaptiveTable_eq_some {A : Mat 𝕋 n n} {s : Vec 𝕋 n}
    {u₀ : Interval (Mat 𝕋 n 1)} {MU : Interval (Mat 𝕋 n p)} {speed : Bool} {T : 𝕋}
    {N i : ℕ}
    {L : LinearSys.VerifyZonoLevel 𝕋 n p}
    (h : (((Array.range (N + 1)).map fun i => Thunk.mk fun _ =>
      LinearSys.verifyZonoLevelFloat A s u₀ MU (halfPow i T) true speed)[i]?).bind Thunk.get
        = some L) : -- --- CONCL ---
    i ≤ N ∧ LinearSys.verifyZonoLevelFloat A s u₀ MU (halfPow i T) true speed = some L
    := by -- --- PROOF ---
  obtain ⟨th, hth, hget⟩ := Option.bind_eq_some_iff.mp h
  rw [Array.getElem?_map, Option.map_eq_some_iff] at hth
  obtain ⟨i', hi', rfl⟩ := hth
  obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hi'
  simp only [Array.getElem_range, Array.size_range] at hget hlt ⊢
  exact ⟨by omega, hget⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
