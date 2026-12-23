module

public import CORALean.ContSet.Zonotope.Float.Theorems.AllPiecesSound
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprEncloseFloatMemOfIsInDomain
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprIsRegularCheckSound
public import CORALean.ContSet.Conversion.Float.Theorems.PolyZonotopeZonotopeFoldContains
public import CORALean.ContSet.Conversion.Float.Theorems.ZonotopeIntervalContains
public import CORALean.ContSet.Interval.Float.Theorems.Basic
public import CORALean.HybridDynamics.Operations.GuardRegionMissFloat
public import CORALean.HybridDynamics.Theorems.LevelSetTightenDomainFloatOuter

@[expose] public section

/-!
# A set that `GuardRegion.missFloat` refuses has no state in the region

A state of the set is in its zonotope and in the box of it. A row certified violated excludes it
from a polytope. For a level set the range holds the function's value at the state, so its sign is
certain, and a contraction to nothing means that no state of the box solves the equality.

## Inputs
* `p` – tuning of the elementary functions
* `k` – Newton steps of `pi`
* `roots` – bisections of a root
* `split` – largest number of halvings of the zonotope
* `G` – region
* `S` – polynomial zonotope

## Hypotheses
* `h` – the set is refused

## Conclusion
* the set and the region are disjoint
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float CORALean.Float.FloatOps CORALean.Float.SoundFloatArithmetic

variable {n : ℕ} {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A refused constraint fails at every state of the box. -/
private theorem aux_missed {p k roots : ℕ} {B : Interval (Vec 𝕋 n)} {c : DynExpr 𝕋 × Bool}
    (h : GuardRegion.step_missed p k roots B c = true) {x : Vec ℝ n}
    (hx : x ∈ B.toSet) : -- --- CONCL ---
    ¬ (if c.2 then c.1.eval x (Fin.elim0 : Vec ℝ 0) = 0
      else c.1.eval x (Fin.elim0 : Vec ℝ 0) ≤ 0) := by -- --- PROOF ---
  intro hc
  simp only [GuardRegion.step_missed, Interval.materialise_eq, Bool.or_eq_true,
    Bool.and_eq_true] at h
  rcases h with ⟨hreg, hsign⟩ | ⟨heq, hnone⟩
  · -- the range holds the value, on one side of zero
    have hv := Interval.mem_vec_iff.mp (DynExpr.encloseFloat_mem_of_isInDomain
      (DynExpr.isRegularCheck_sound hreg).1 hx
      (show (Fin.elim0 : Vec ℝ 0) ∈ _ from fun i => i.elim0)) 0
    rcases hsign with hpos | ⟨heq, hneg⟩
    · have h0 := toReal_lt_of_ltStrict hpos
      rw [toReal_zero] at h0
      split_ifs at hc <;> linarith [hv.1]
    · have h0 := toReal_lt_of_ltStrict hneg
      rw [toReal_zero] at h0
      rw [if_pos heq] at hc
      linarith [hv.2]
  · -- a state on the level set would be in the contracted box
    rw [if_pos heq] at hc
    obtain ⟨r, hr, -⟩ := Float.LevelSet.tightenDomainFloat_outer p k roots [c.1] B hx
      fun f hf => by rw [List.mem_singleton.mp hf]; exact hc
    rw [hr] at hnone
    simp at hnone


-- =======================================  MAIN THEOREM  ======================================= --

/-- A refused set is disjoint from the region. -/
theorem GuardRegion.missFloat_sound {p k roots split : ℕ} {G : GuardRegion 𝕋 n}
    {S : PolyZonotope (Vec 𝕋 n)} (h : G.missFloat p k roots split S = true) : -- --- CONCL ---
    Disjoint S.toSet G.toSet := by -- --- PROOF ---
  refine Set.disjoint_left.mpr fun x hx hG => ?_
  have hZ : x ∈ S.zonotopeFold.toSet := PolyZonotope.zonotopeFold_contains S hx
  unfold GuardRegion.missFloat at h
  rw [Zonotope.materialise_eq] at h
  cases G with
  | polytope P => exact Set.disjoint_left.mp (IsDisjoint.isDisjoint_sound _ _ h) hZ hG
  | level cs =>
    -- a box that holds the state misses a constraint
    obtain ⟨B, hB, hxB⟩ := Zonotope.exists_box_of_allPieces h hZ
    obtain ⟨c, hc, hm⟩ := List.any_eq_true.mp hB
    exact aux_missed hm hxB (hG c hc)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
