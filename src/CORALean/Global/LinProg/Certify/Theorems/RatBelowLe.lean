module

public import CORALean.Global.LinProg.Certify.Operations.RatBelow
public import CORALean.Global.LinProg.Certify.Theorems.CertifyExactSound

@[expose] public section

/-!
# `LinProg.ratBelow` is below

It is the lower bound that `LinProg.certifyExact` proves of a constant cost.

## Inputs
* `q` – rational number

## Hypotheses
* none

## Conclusion
* the scalar, where there is one, is at most `q`
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinProg.ratBelow_le {q : ℚ} : -- --- CONCL ---
    ∀ v ∈ ratBelow (𝕋 := 𝕋) q, toReal v ≤ q := by -- --- PROOF ---
  intro v h
  unfold ratBelow at h
  rw [Option.mem_def] at h
  split at h
  · rename_i p hp
    -- the one certificate is that of the cost `q`
    have hq : p.1 = (#[], fun _ => 0, q) := by
      unfold LinProg.certifyExact at hp
      simp only [bind, Except.bind, pure, Except.pure] at hp
      split at hp
      · simp at hp
      · simp only [List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, Except.ok.injEq,
          List.cons.injEq, and_true] at hp
        rw [← hp]
    -- its bound at the point `0` of the program
    have hb := (LinProg.certifyExact_sound _ _ hp p (by simp)).1 v h (fun _ => 0)
      (by
        have h0 : toReal (zero : 𝕋) = 0 := toReal_zero
        simp only [LinProg.Feasible, Set.mem_setOf_eq]
        refine ⟨fun i => i.elim0, fun i => i.elim0, fun j => ?_⟩
        obtain rfl : j = 0 := Subsingleton.elim _ _
        refine ⟨fun l hl => ?_, fun u hu => ?_⟩
        · simp [LinProg.lowerAt] at hl
          rw [← hl.2]
          exact h0.le
        · simp [LinProg.upperAt] at hu
          rw [← hu.2]
          exact h0.ge)
    simpa [hq] using hb
  · simp at h

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
