module

public import CORALean.ContDynamics.LinearSys.Operations.VerifyReachProgramFloat
public import CORALean.ContDynamics.LinearSys.Theorems.VerifyDotFloatReal
public import CORALean.ContDynamics.LinearSys.Theorems.VerifyInnerSetMem

@[expose] public section

/-!
# The reach program ranges over the inner approximation

Over ℝ, where nothing is rounded, its values are `a'(c - v₀) - a'z` over the points `z` of the inner
approximation, so its least value gives the largest `a'z`. In floats the program is the rounded one,
and `IndexedProgram.certify_encloses` bounds its value.

## Inputs
* `Z` – zonotope with a box
* `ρ` – radius of the ball
* `a` – normal

## Hypotheses
* `hr` – the box has no negative width
* `h0` – the ball has a vertex

## Conclusion
* `a'(c - v₀)` minus the values of the program are the values `a'z` over the inner approximation
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {q : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearSys.verifyReachProgramFloat_meaning (Z : LinearSys.VerifyZono ℝ q)
    (hr : ∀ i, 0 ≤ Z.r i) (ρ : ℝ) (h0 : 0 < LinearSys.verifyBallCopies q ρ)
    (a : Vec ℝ q) : -- --- CONCL ---
    let P := LinearSys.verifyReachProgramFloat Z ρ a
    (fun y => ∑ i, a i * (Z.c i - (LinearSys.verifyBallVertex ρ 0 : Vec ℝ q) i) - P.value y) ''
      P.Feasible =
        (fun z => ∑ i, a i * z i) '' LinearSys.verifyInnerSet Z ρ := by -- --- PROOF ---
  intro P
  -- the value of the program at tied factors
  have hval : ∀ y, P.value y = -∑ i, a i * ∑ j, Z.generators[j] i * y (⟨0, h0⟩, j) := by
    intro y
    have hswap : ∑ i, a i * ∑ j, Z.generators[j] i * y (⟨0, h0⟩, j) =
        ∑ j, LinearSys.verifyDotFloat a Z.generators[j] * y (⟨0, h0⟩, j) := by
      simp only [Finset.mul_sum, LinearSys.verifyDotFloat_real, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    rw [hswap]
    show ∑ i : Fin (LinearSys.verifyBallCopies q ρ) × Fin Z.generators.length,
      (if i.1.1 = 0 then -LinearSys.verifyDotFloat a Z.generators[i.2] else 0) * y i = _
    rw [Fintype.sum_prod_type, Finset.sum_eq_single ⟨0, h0⟩]
    · simp [Finset.sum_neg_distrib]
    · intro l _ hl
      have : l.1 ≠ 0 := fun h => hl (Fin.ext h)
      simp [this]
    · simp
  -- the feasible points
  have hfeas : ∀ y, y ∈ P.Feasible ↔ (∀ i, |y i| ≤ 1) ∧
      ∀ row ∈ LinearSys.verifyTieRowsFloat Z ρ, ∑ i, toReal (row.1 i) * y i = toReal row.2 := by
    intro y
    constructor
    · rintro ⟨-, h2, h3⟩
      exact ⟨fun i => abs_le.mpr ⟨(h3 i).1 _ rfl, (h3 i).2 _ rfl⟩, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨by simp [P, LinearSys.verifyReachProgramFloat], h2,
        fun i => ⟨fun l hl => ?_, fun u hu => ?_⟩⟩
      · cases hl; exact (abs_le.mp (h1 i)).1
      · cases hu; exact (abs_le.mp (h1 i)).2
  -- the value at the point of the factors
  have hpt : ∀ y : Fin (LinearSys.verifyBallCopies q ρ) × Fin Z.generators.length → ℝ,
      ∑ i, a i * (Z.c i - (LinearSys.verifyBallVertex ρ 0 : Vec ℝ q) i) - P.value y =
        ∑ i, a i * (Z.c i - (LinearSys.verifyBallVertex ρ 0 : Vec ℝ q) i +
          ∑ j, Z.generators[j] i * y (⟨0, h0⟩, j)) := fun y => by
    rw [hval, sub_neg_eq_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  ext t
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨h1, h2⟩ := (hfeas y).mp hy
    exact ⟨_, (LinearSys.mem_verifyInnerSet_iff Z hr ρ h0 _).mpr ⟨y, h1, h2, fun i => rfl⟩,
      (hpt y).symm⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨y, h1, h2, h3⟩ := (LinearSys.mem_verifyInnerSet_iff Z hr ρ h0 z).mp hz
    refine ⟨y, (hfeas y).mpr ⟨h1, h2⟩, (hpt y).trans ?_⟩
    exact Finset.sum_congr rfl fun i _ => by rw [h3 i]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
