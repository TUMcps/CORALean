module

public import CORALean.Global.LinProg.Certify.Operations.RowsPointsCertified
public import CORALean.Global.LinProg.Certify.Definitions.RowsEnlarged
public import CORALean.Global.LinProg.Certify.Theorems.RowSizeEqNorm
public import Mathlib.Data.Rat.BigOperators

@[expose] public section

/-!
# The points given for a polytope hold its rows

## Inputs
* `H` – the rows of the polytope
* `tol` – the tolerance
* `P` – the points

## Hypotheses
* none

## Conclusion
* every point that is given lies in the polytope with its rows enlarged by the tolerance
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The excess and its unit as real numbers. -/
private theorem HalfspaceRows.aux_excess (n : ℕ) (a : Array 𝕋) (b : 𝕋)
    (p : Array 𝕋) : -- --- CONCL ---
    let e := HalfspaceRows.step_excess n a b p
    (e.1 : ℝ) = HalfspaceRows.rowValue a (LinProg.hullPoint n p) - toReal b ∧
      (e.2 : ℝ) = LinProg.rowSlack a b (LinProg.hullPoint n p) := by -- --- PROOF ---
  simp only [HalfspaceRows.step_excess, HalfspaceRows.rowValue, LinProg.rowSlack, LinProg.hullPoint,
    ← LinProg.rowSize_eq_norm]
  simp only [← ToRat.toReal_toRat]
  push_cast
  exact ⟨rfl, rfl⟩


-- =======================================  MAIN THEOREM  ======================================= --

theorem HalfspaceRows.pointsCertified_within {H : HalfspaceRows 𝕋} {tol : 𝕋}
    {P : Array (Array 𝕋)} : -- --- CONCL ---
    ∀ Q ∈ H.pointsCertified tol P, ∀ p ∈ Q,
      LinProg.hullPoint H.n p ∈ H.enlarged (toReal tol) H.n := by -- --- PROOF ---
  intro Q hQ p hp
  simp only [HalfspaceRows.pointsCertified, Option.mem_def, Option.ite_none_right_eq_some,
    Option.some.injEq, Array.all_eq_true_iff_forall_mem] at hQ
  obtain ⟨hall, rfl⟩ := hQ
  have h := hall p hp
  simp only [HalfspaceRows.step_holds, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  -- an inequality
  · obtain ⟨h1, h2⟩ := HalfspaceRows.aux_excess H.n (H.A.getD i #[]) (H.b.getD i zero) p
    have := (Rat.cast_le (K := ℝ)).mpr (h.1 i hi)
    push_cast at this
    rw [h1, h2, ToRat.toReal_toRat] at this
    linarith
  -- an equality both ways
  · obtain ⟨h1, h2⟩ := HalfspaceRows.aux_excess H.n (H.Ae.getD i #[]) (H.be.getD i zero) p
    have := (Rat.cast_le (K := ℝ)).mpr (h.2 i hi)
    push_cast at this
    rwa [h1, h2, ToRat.toReal_toRat] at this

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
