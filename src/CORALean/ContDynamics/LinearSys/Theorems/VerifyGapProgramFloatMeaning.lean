module

public import CORALean.ContDynamics.LinearSys.Operations.VerifyGapProgramFloat
public import CORALean.ContDynamics.LinearSys.Theorems.VerifyDotFloatReal
public import CORALean.ContDynamics.LinearSys.Theorems.VerifyInnerSetMem

@[expose] public section

/-!
# The gap program measures the distance of the inner approximation to a polytope

Over ℝ, where nothing is rounded, it takes a value of at most `u` exactly if two points of the sets
are at most `u` apart, so its least value is their 1-norm distance. In floats the program is the
rounded one, and `IndexedProgram.certify_encloses` bounds its value.

## Inputs
* `Z` – zonotope with a box
* `ρ` – radius of the ball
* `P` – halfspaces of a specification
* `u` – bound

## Hypotheses
* `hr` – the box has no negative width
* `h0` – the ball has a vertex

## Conclusion
* the program has a value of at most `u` exactly if a point of the inner approximation and one of
  the polytope are at most `u` apart in the 1-norm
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

theorem LinearSys.verifyGapProgramFloat_meaning (Z : LinearSys.VerifyZono ℝ q)
    (hr : ∀ i, 0 ≤ Z.r i) (ρ : ℝ) (h0 : 0 < LinearSys.verifyBallCopies q ρ)
    (P : LinearSys.VerifyPolytope ℝ q) (u : ℝ) : -- --- CONCL ---
    let L := LinearSys.verifyGapProgramFloat Z ρ P
    (∃ y ∈ L.Feasible, L.value y ≤ u) ↔
      ∃ z ∈ LinearSys.verifyInnerSet Z ρ, ∃ x ∈ P.toSet, ∑ i, |z i - x i| ≤ u := by -- --- PROOF ---
  intro L
  have hval : ∀ y, L.value y = ∑ i, y (Sum.inl i) := by
    intro y
    show ∑ i, toReal (Sum.elim (fun _ => FloatOps.one) (Sum.elim (fun _ => FloatOps.zero)
      fun _ => FloatOps.zero) i : ℝ) * y i = _
    simp [Fintype.sum_sum_type, toReal_one, toReal_zero]
  -- the two rows of the slack in coordinate `r`
  have hslack : ∀ (y : Fin q ⊕ (Fin (LinearSys.verifyBallCopies q ρ) × Fin Z.generators.length) ⊕
      Fin q → ℝ) (r : Fin q) (s : ℝ),
      ∑ i, (Sum.elim (fun k => if k = r then neg one else FloatOps.zero)
        (Sum.elim (fun i : Fin (LinearSys.verifyBallCopies q ρ) × Fin Z.generators.length =>
          if i.1.1 = 0 then mulUp s (Z.generators[i.2] r) else FloatOps.zero)
          fun k => if k = r then neg s else FloatOps.zero) i : ℝ) * y i =
        -y (Sum.inl r) + (s * (∑ j, Z.generators[j] r * y (Sum.inr (Sum.inl (⟨0, h0⟩, j)))) -
          s * y (Sum.inr (Sum.inr r))) := by
    intro y r s
    have hcopy : ∑ i : Fin (LinearSys.verifyBallCopies q ρ) × Fin Z.generators.length,
        (if i.1.1 = 0 then s * Z.generators[i.2] r else 0) * y (Sum.inr (Sum.inl i)) =
          s * ∑ j, Z.generators[j] r * y (Sum.inr (Sum.inl (⟨0, h0⟩, j))) := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single ⟨0, h0⟩]
      · simp [Finset.mul_sum, mul_assoc]
      · intro l _ hl
        have : l.1 ≠ 0 := fun h => hl (Fin.ext h)
        simp [this]
      · simp
    -- a coordinate of the slack and of the point
    have hone : ∀ (c : ℝ) (f : Fin q → ℝ), ∑ k, (if k = r then c else 0) * f k = c * f r := by
      intro c f
      simp
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    refine (congrArg₂ (· + ·) (hone (-1) fun k => y (Sum.inl k))
      (congrArg₂ (· + ·) hcopy (hone (-s) fun k => y (Sum.inr (Sum.inr k))))).trans ?_
    ring
  -- the feasible points
  have hfeas : ∀ y, y ∈ L.Feasible ↔ (fun i => y (Sum.inr (Sum.inr i))) ∈ P.toSet ∧
      (∀ r, |Z.c r - (LinearSys.verifyBallVertex ρ 0 : Vec ℝ q) r +
        ∑ j, Z.generators[j] r * y (Sum.inr (Sum.inl (⟨0, h0⟩, j))) -
          y (Sum.inr (Sum.inr r))| ≤ y (Sum.inl r)) ∧
      (∀ i, |y (Sum.inr (Sum.inl i))| ≤ 1) ∧
      ∀ row ∈ LinearSys.verifyTieRowsFloat Z ρ,
        ∑ i, toReal (row.1 i) * y (Sum.inr (Sum.inl i)) = toReal row.2 := by
    intro y
    have hrow : ∀ ab : Vec ℝ q × ℝ, ∑ i, toReal (Sum.elim (fun _ => FloatOps.zero)
        (Sum.elim (fun _ => FloatOps.zero) fun k => ab.1 k) i : ℝ) * y i =
          ∑ i, toReal (ab.1 i) * y (Sum.inr (Sum.inr i)) := by
      intro ab
      simp [Fintype.sum_sum_type, toReal_zero]
    -- a tie row reads the factors alone
    have htie : ∀ row : (Fin (LinearSys.verifyBallCopies q ρ) × Fin Z.generators.length → ℝ) × ℝ,
        ∑ i, toReal (Sum.elim (fun _ => FloatOps.zero)
          (Sum.elim row.1 fun _ => FloatOps.zero) i : ℝ) * y i =
            ∑ i, toReal (row.1 i) * y (Sum.inr (Sum.inl i)) := by
      intro row
      simp [Fintype.sum_sum_type, toReal_zero]
    -- the rows of the program are the four conditions
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun ab hab => ?_, fun r => ?_, fun i => ?_, fun row hr => ?_⟩
      · rw [← hrow]
        exact h1 (_, ab.2) (List.mem_append_left _ (List.mem_map.mpr ⟨ab, hab, rfl⟩))
      · have hs : ∀ s ∈ [(one : ℝ), neg one], _ := fun s hs => h1 _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨r, List.mem_finRange r, List.mem_map.mpr ⟨s, hs, rfl⟩⟩))
        have hp := (hslack y r 1).symm.trans_le (hs one (by simp))
        have hm := (hslack y r (-1)).symm.trans_le (hs (neg one) (by simp))
        replace hp : _ ≤ -(1 : ℝ) * (Z.c r - (LinearSys.verifyBallVertex ρ 0 : Vec ℝ q) r) := hp
        replace hm : _ ≤ -(-1 : ℝ) * (Z.c r - (LinearSys.verifyBallVertex ρ 0 : Vec ℝ q) r) := hm
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · exact abs_le.mpr ⟨(h3 (Sum.inr (Sum.inl i))).1 _ rfl, (h3 (Sum.inr (Sum.inl i))).2 _ rfl⟩
      · rw [← htie]
        exact h2 (_, row.2) (List.mem_map.mpr ⟨row, hr, rfl⟩)
    -- back, row by row
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨fun row hr => ?_, fun row hr => ?_, fun i => ?_⟩
      · rcases List.mem_append.mp hr with hr | hr
        · obtain ⟨ab, hab, rfl⟩ := List.mem_map.mp hr
          exact (hrow ab).trans_le (h1 ab hab)
        · obtain ⟨r, -, hr⟩ := List.mem_flatMap.mp hr
          obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
          obtain ⟨ha, hb⟩ := abs_le.mp (h2 r)
          refine (hslack y r s).trans_le ?_
          show _ ≤ -s * (Z.c r - (LinearSys.verifyBallVertex ρ 0 : Vec ℝ q) r)
          rcases List.mem_cons.mp hs with rfl | hs
          · show _ ≤ -(1 : ℝ) * _
            show -y (Sum.inl r) + ((1 : ℝ) * _ - (1 : ℝ) * _) ≤ _
            linarith
          · cases List.mem_singleton.mp hs
            show -y (Sum.inl r) + ((-1 : ℝ) * _ - (-1 : ℝ) * _) ≤ -(-1 : ℝ) * _
            linarith
      · obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hr
        exact (htie row).trans (h4 row hrow)
      -- the bounds of the variables
      · rcases i with r | i | r
        · refine ⟨fun l hl => ?_, fun u hu => ?_⟩
          · cases hl; exact le_trans (abs_nonneg _) (h2 r)
          · cases hu
        · refine ⟨fun l hl => ?_, fun u hu => ?_⟩
          · cases hl; exact (abs_le.mp (h3 i)).1
          · cases hu; exact (abs_le.mp (h3 i)).2
        · refine ⟨fun l hl => ?_, fun u hu => ?_⟩
          · cases hl
          · cases hu
  -- the least slacks are the entries of `|z - x|`
  constructor
  · rintro ⟨y, hy, hle⟩
    obtain ⟨h1, h2, h3, h4⟩ := (hfeas y).mp hy
    refine ⟨_, (LinearSys.mem_verifyInnerSet_iff Z hr ρ h0 _).mpr ⟨_, h3, h4, fun i => rfl⟩, _, h1,
      ?_⟩
    exact le_trans (Finset.sum_le_sum fun r _ => h2 r) ((hval y).symm.trans_le hle)
  · rintro ⟨z, hz, x, hx, hle⟩
    obtain ⟨β, h3, h4, h5⟩ := (LinearSys.mem_verifyInnerSet_iff Z hr ρ h0 z).mp hz
    refine ⟨Sum.elim (fun i => |z i - x i|) (Sum.elim β x),
      (hfeas _).mpr ⟨hx, fun r => ?_, h3, h4⟩, (hval _).trans_le hle⟩
    show |_ + ∑ j, Z.generators[j] r * β (⟨0, h0⟩, j) - x r| ≤ |z r - x r|
    rw [h5 r]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
