module

public import CORALean.ContSet.Interval.Float.Theorems.Basic
public import CORALean.ContSet.Interval.Float.Theorems.SubMemResidual
public import CORALean.ContSet.Zonotope.Float.Operations.Basic
public import CORALean.ContSet.Zonotope.Float.Theorems.ToSetPoint

@[expose] public section

/-!
# `Zonotope.pointIn` holds the box

A point of the box is the stored corner plus its distance to it, which the error box holds.

## Inputs
* `I` – box
* `x` – point

## Hypotheses
* `hx` – the point lies in the box

## Conclusion
* the point lies in the zonotope
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Zonotope.mem_pointIn (I : Interval (Vec 𝕋 n)) {x : Vec ℝ n}
    (hx : x ∈ I.toSet) : -- --- CONCL ---
    x ∈ (Zonotope.pointIn I).toSet := by -- --- PROOF ---
  -- the corner is a point of the nominal zonotope, as it is one of `Zonotope.point`
  have h0 : toRealVec I.inf ∈ (Zonotope.point I.inf).toSet := by
    rw [Zonotope.toSet_point]
    exact Set.mem_singleton _
  obtain ⟨z, hz, e, he, hsum⟩ := h0
  have he0 : e = 0 := by
    have hE : (Zonotope.point I.inf).I_error.toSet = {0} := Interval.origin_exact n
    exact Set.mem_singleton_iff.mp (hE ▸ he)
  refine ⟨z, hz, _, Interval.sub_mem_residual (stored := I.inf) hx, ?_⟩
  have hz' : z = toRealVec I.inf := by simpa [he0] using hsum
  rw [hz']
  funext i
  exact add_sub_cancel _ _

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
