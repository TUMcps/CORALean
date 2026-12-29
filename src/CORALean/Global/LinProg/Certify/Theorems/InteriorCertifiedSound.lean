module

public import CORALean.Global.LinProg.Certify.Operations.InteriorCertified
public import CORALean.Global.LinProg.Certify.Theorems.FactorCheckIff
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Algebra.Monoid

@[expose] public section

/-!
# A constrained zonotope proved to have an interior point has one

The factors `y` move with a point `w` near `c + G y` by `∑ (wᵢ - c - G y)ᵢ dᵢ`: that keeps the
constraints, gives the point `w`, and stays in the unit box near `y`, where only factors off its
faces move.

## Inputs
* `S` – the set
* `tol` – the thickness that is refused
* `x` – the factors of the solver

## Hypotheses
* `h` – the answer is `true`

## Conclusion
* the set has an interior point
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- =======================================  MAIN THEOREM  ======================================= --

theorem ExactConZonotope.interiorCertified_sound {S : ExactConZonotope} {tol : ℚ} {x : Array ℚ}
    (h : S.interiorCertified tol x = true) : -- --- CONCL ---
    (interior S.toSet).Nonempty := by -- --- PROOF ---
  simp only [interiorCertified, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    true_implies] at h
  generalize repairFactors S.A S.b ((1 : ℚ) / 2 ^ 30) x = y at h
  obtain ⟨hy, hd⟩ := h
  have hy := (S.isFactorQ_iff y).mp hy
  -- the factors and the directions as reals, and what was checked of them
  set Y : Fin S.m → ℝ := fun j => ((y.getD j 0 : ℚ) : ℝ) with hY
  set D : Fin S.n → Fin S.m → ℝ := fun i j => (((S.step_direction y i).getD j 0 : ℚ) : ℝ) with hD
  have hA : ∀ i, ∀ k < S.b.size, ∑ j : Fin S.m, (entry S.A k j : ℝ) * D i j = 0 := fun i k hk => by
    have := hd i
    simp only [step_moves, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      decide_eq_true_eq] at this
    have h1 := this.1.1 k hk
    rw [← Rat.cast_inj (α := ℝ)] at h1
    push_cast at h1
    exact h1
  -- a direction moves the point along one axis
  have hG : ∀ i k : Fin S.n, ∑ j : Fin S.m, (entry S.G k j : ℝ) * D i j =
      if i = k then 1 else 0 := fun i k => by
    have := hd i
    simp only [step_moves, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
      decide_eq_true_eq] at this
    have h1 := this.1.2 k
    rw [← Rat.cast_inj (α := ℝ)] at h1
    push_cast at h1
    rw [h1]
    simp only [Fin.ext_iff, eq_comm]
    split_ifs <;> simp
  -- only factors off the faces move
  have hF : ∀ i j, D i j = 0 ∨ |Y j| < 1 := fun i j => by
    have := hd i
    simp only [step_moves, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
      decide_eq_true_eq] at this
    exact (this.2 j).1.imp (fun h => by simp only [hD, h, Rat.cast_zero]) fun h => by
      rw [hY, ← Rat.cast_abs]
      exact_mod_cast h
  -- the factors of a point near `z`
  set z := S.point Y with hz
  set X : (Fin S.n → ℝ) → Fin S.m → ℝ := fun w j => Y j + ∑ i, (w i - z i) * D i j with hX
  have hcont : ∀ j, Continuous fun w => X w j := fun j =>
    continuous_const.add (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).sub continuous_const).mul continuous_const)
  have hXz : X z = Y := by
    funext j
    simp [hX]
  refine ⟨z, mem_interior_iff_mem_nhds.mpr ?_⟩
  -- near `z` every factor stays in the unit box
  have hbox : ∀ᶠ w in nhds z, ∀ j, |X w j| ≤ 1 := by
    refine Filter.eventually_all.mpr fun j => ?_
    by_cases hj : |Y j| < 1
    · have ht : Filter.Tendsto (fun w => |X w j|) (nhds z) (nhds |Y j|) := by
        have := ((hcont j).abs).tendsto z
        rwa [hXz] at this
      exact (ht.eventually (gt_mem_nhds hj)).mono fun w hw => le_of_lt hw
    · -- a factor on a face does not move
      refine Filter.Eventually.of_forall fun w => ?_
      have : X w j = Y j := by
        simp [hX, fun i => (hF i j).resolve_right hj]
      rw [this]
      exact hy.1 j
  refine hbox.mono fun w hw => ⟨X w, ⟨hw, fun k hk => ?_⟩, ?_⟩
  -- the constraints hold, as no direction leaves them
  · have : ∑ j : Fin S.m, (entry S.A k j : ℝ) * X w j =
        ∑ j : Fin S.m, (entry S.A k j : ℝ) * Y j +
          ∑ i, (w i - z i) * ∑ j : Fin S.m, (entry S.A k j : ℝ) * D i j := by
      simp only [hX, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
    rw [this, hy.2 k hk]
    simp [fun i => hA i k hk]
  -- and the point is `w`
  · funext k
    have : ∑ j : Fin S.m, (entry S.G k j : ℝ) * X w j =
        ∑ j : Fin S.m, (entry S.G k j : ℝ) * Y j +
          ∑ i, (w i - z i) * ∑ j : Fin S.m, (entry S.G k j : ℝ) * D i j := by
      simp only [hX, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
    have hzk : z k = (S.c.getD k 0 : ℚ) + ∑ j : Fin S.m, (entry S.G k j : ℝ) * Y j := rfl
    show (S.c.getD k 0 : ℚ) + ∑ j : Fin S.m, (entry S.G k j : ℝ) * X w j = w k
    rw [this, ← add_assoc, ← hzk]
    simp [hG]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
