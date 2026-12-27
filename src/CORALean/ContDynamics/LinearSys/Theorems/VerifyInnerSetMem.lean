module

public import CORALean.ContDynamics.LinearSys.Definitions.Basic
public import CORALean.ContDynamics.LinearSys.Operations.VerifyTieRowsFloat
public import CORALean.ContDynamics.LinearSys.Theorems.VerifyZonoGeneratorsMem
public import CORALean.Global.Float.Instances.Real.Instances

@[expose] public section

/-!
# The points of the inner approximation by the tied copies of the factors

`z` lies in the eroded set exactly if every vertex `v_k` of the ball keeps `z + v_k` in `Z`: one
copy of the factors per vertex, all of them for the same point `z = c - v₀ + G β₀`. That is what the
rows `LinearSys.verifyTieRowsFloat` of the programs say, here over ℝ, where nothing is rounded.

## Inputs
* `Z` – zonotope with a box
* `ρ` – radius of the ball
* `z` – point

## Hypotheses
* `hr` – the box has no negative width
* `h0` – the ball has a vertex

## Conclusion
* `z` lies in the inner approximation exactly if it has factors in `[-1, 1]` that satisfy the tie
  rows
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {q : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- `Σⱼ gⱼᵣ y_{kj}`, copy `k` of the factors in coordinate `r`. -/
private noncomputable def LinearSys.aux_part (Z : LinearSys.VerifyZono ℝ q) {V : ℕ}
    (y : Fin V × Fin Z.generators.length → ℝ) (k : Fin V) (r : Fin q) : ℝ :=
  ∑ j, Z.generators[j] r * y (k, j)

/-- The tie rows hold when every copy moves by its vertex. -/
private theorem LinearSys.aux_ties (Z : LinearSys.VerifyZono ℝ q) (ρ : ℝ)
    (y : Fin (LinearSys.verifyBallCopies q ρ) × Fin Z.generators.length → ℝ)
    (h0 : 0 < LinearSys.verifyBallCopies q ρ) : -- --- CONCL ---
    (∀ row ∈ LinearSys.verifyTieRowsFloat Z ρ, ∑ i, toReal (row.1 i) * y i = toReal row.2) ↔
      ∀ k r, LinearSys.aux_part Z y k r - LinearSys.aux_part Z y ⟨0, h0⟩ r =
        (LinearSys.verifyBallVertex ρ k : Vec ℝ q) r -
          (LinearSys.verifyBallVertex ρ 0 : Vec ℝ q) r := by -- --- PROOF ---
  -- the sum of a row of copy `k`
  have hsum : ∀ (k : Fin (LinearSys.verifyBallCopies q ρ)) (r : Fin q), k.1 ≠ 0 →
      ∑ i : Fin (LinearSys.verifyBallCopies q ρ) × Fin Z.generators.length,
        (if i.1.1 = k.1 then Z.generators[i.2] r else if i.1.1 = 0 then -Z.generators[i.2] r
          else 0) * y i = LinearSys.aux_part Z y k r - LinearSys.aux_part Z y ⟨0, h0⟩ r := by
    intro k r hk
    rw [Fintype.sum_prod_type]
    have hcopy : ∀ l : Fin (LinearSys.verifyBallCopies q ρ), ∑ j,
        (if l.1 = k.1 then Z.generators[j] r else if l.1 = 0 then -Z.generators[j] r else 0) *
          y (l, j) = (if l = k then LinearSys.aux_part Z y k r else 0) +
            if l = ⟨0, h0⟩ then -LinearSys.aux_part Z y ⟨0, h0⟩ r else 0 := by
      -- copy `k`, copy 0 or none of them
      intro l
      by_cases h1 : l = k
      · subst h1
        have : l ≠ ⟨0, h0⟩ := fun h => hk (congrArg Fin.val h)
        simp [this, LinearSys.aux_part]
      · have h1' : l.1 ≠ k.1 := fun h => h1 (Fin.ext h)
        by_cases h2 : l = ⟨0, h0⟩
        · subst h2
          simp [h1, Ne.symm hk, LinearSys.aux_part, Finset.sum_neg_distrib]
        · have h2' : l.1 ≠ 0 := fun h => h2 (Fin.ext h)
          simp [h1, h2, h1', h2']
    -- the two copies that remain
    simp only [hcopy, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  constructor
  · intro h k r
    by_cases hk : k.1 = 0
    · have : k = ⟨0, h0⟩ := Fin.ext hk
      subst this
      simp
    · rw [← hsum k r hk]
      refine h _ (List.mem_flatMap.mpr ⟨k.1, List.mem_range'_1.mpr ⟨by omega, by omega⟩,
        List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩⟩)
  -- back: the row belongs to a copy and a coordinate
  · intro h row hrow
    obtain ⟨k, hk, hrow⟩ := List.mem_flatMap.mp hrow
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp hrow
    obtain ⟨hk1, hk2⟩ := List.mem_range'_1.mp hk
    have hkV : k < LinearSys.verifyBallCopies q ρ := by omega
    exact (hsum ⟨k, hkV⟩ r (by show k ≠ 0; omega)).trans (h ⟨k, hkV⟩ r)


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearSys.mem_verifyInnerSet_iff (Z : LinearSys.VerifyZono ℝ q) (hr : ∀ i, 0 ≤ Z.r i)
    (ρ : ℝ) (h0 : 0 < LinearSys.verifyBallCopies q ρ) (z : Vec ℝ q) : -- --- CONCL ---
    z ∈ LinearSys.verifyInnerSet Z ρ ↔
      ∃ y : Fin (LinearSys.verifyBallCopies q ρ) × Fin Z.generators.length → ℝ,
        (∀ i, |y i| ≤ 1) ∧
        (∀ row ∈ LinearSys.verifyTieRowsFloat Z ρ, ∑ i, toReal (row.1 i) * y i = toReal row.2) ∧
        ∀ i, z i = Z.c i - (LinearSys.verifyBallVertex ρ 0 : Vec ℝ q) i +
          ∑ j, Z.generators[j] i * y (⟨0, h0⟩, j) := by -- --- PROOF ---
  -- the factors of every vertex's point
  constructor
  · intro hz
    choose β hβ h using fun k : Fin (LinearSys.verifyBallCopies q ρ) =>
      (LinearSys.VerifyZono.mem_toSet_iff hr _).mp (hz k.1 k.2)
    have hpart : ∀ k i, z i + (LinearSys.verifyBallVertex ρ k.1 : Vec ℝ q) i =
        Z.c i + LinearSys.aux_part Z (fun i => β i.1 i.2) k i := fun k i => h k i
    refine ⟨fun i => β i.1 i.2, fun i => hβ _ _,
      (LinearSys.aux_ties Z ρ _ h0).mpr fun k r => ?_, fun i => ?_⟩
    · linarith [hpart k r, hpart ⟨0, h0⟩ r]
    · have := hpart ⟨0, h0⟩ i
      change z i = Z.c i - _ + LinearSys.aux_part Z (fun i => β i.1 i.2) ⟨0, h0⟩ i
      linarith
  -- back: the tie rows move the point of copy 0 to that of copy `k`
  · rintro ⟨y, hy, hties, hz⟩ k hk
    refine (LinearSys.VerifyZono.mem_toSet_iff hr _).mpr
      ⟨fun j => y (⟨k, hk⟩, j), fun j => hy _, fun i => ?_⟩
    have := (LinearSys.aux_ties Z ρ y h0).mp hties ⟨k, hk⟩ i
    show z i + (LinearSys.verifyBallVertex ρ k : Vec ℝ q) i =
      Z.c i + LinearSys.aux_part Z y ⟨k, hk⟩ i
    have hz' : z i = Z.c i - _ + LinearSys.aux_part Z y ⟨0, h0⟩ i := hz i
    linarith

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
