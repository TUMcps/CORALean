module

public import CORALean.ContSet.Ellipsoid.Float.Operations.CheckHyperplaneDist
public import CORALean.ContSet.Ellipsoid.Float.Theorems.HoldsOffsetSound
public import CORALean.ContSet.Ellipsoid.Real.Theorems.MemToSetIffDot
public import CORALean.ContSet.Ellipsoid.Real.Theorems.OfShapeEq
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A distance that passes the check is the distance to the hyperplane

## Inputs
* `tol` – tolerance
* `β` – offset of the hyperplane
* `d` – the claimed distance
* `αl` – witness below the root
* `αu` – witness above the root
* `σl` – witness below the second root
* `σu` – witness above the second root
* `Q` – the shape matrix
* `q` – the center
* `a` – witness or normal

## Hypotheses
* `h` – the check passes

## Conclusion
* `d · √(aᵀ a)` is near `|β - aᵀ q| - √(aᵀ Q a)`, and no point of the ellipsoid is nearer to the
  hyperplane than that
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix

variable {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Ellipsoid.checkHyperplaneDist_sound {tol β d αl αu σl σu : ℚ}
    {Q : Matrix (Fin n) (Fin n) ℚ} {q a : Fin n → ℚ}
    (h : Ellipsoid.checkHyperplaneDist tol Q q a β d αl αu σl σu = true) : -- --- CONCL ---
    abs ((d : ℝ) * √((a ⬝ᵥ a : ℚ) : ℝ) + √((a ⬝ᵥ (Q *ᵥ a) : ℚ) : ℝ) - |(β : ℝ) - (a ⬝ᵥ q : ℚ)|) ≤
        tol * (1 + |(β : ℝ) - (a ⬝ᵥ q : ℚ)|) ∧
      ∀ x ∈ (Real.Ellipsoid.ofShape (Q.map (Rat.cast : ℚ → ℝ)) fun i => (q i : ℝ)).toSet,
        |(β : ℝ) - (a ⬝ᵥ q : ℚ)| - √((a ⬝ᵥ (Q *ᵥ a) : ℚ) : ℝ) ≤
          |(β : ℝ) - (fun i => (a i : ℝ)) ⬝ᵥ x| := by -- --- PROOF ---
  simp only [Ellipsoid.checkHyperplaneDist, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hQo, ⟨⟨⟨⟨⟨⟨⟨⟨-, hal⟩, hal2⟩, hau⟩, hau2⟩, hsl⟩, hsl2⟩, hsu⟩, hsu2⟩⟩,
    n1⟩, n2⟩, n3⟩, n4⟩ := h
  have hQ := (Ellipsoid.holdsOffset_sound hQo).1
  set A : ℚ := a ⬝ᵥ a with hA
  set S : ℚ := a ⬝ᵥ (Q *ᵥ a) with hS
  set m : ℚ := |β - a ⬝ᵥ q| with hm
  have hmr : |(β : ℝ) - (a ⬝ᵥ q : ℚ)| = (m : ℝ) := by rw [hm]; push_cast; rfl
  -- the witnesses enclose the two roots
  have br : ∀ {l u x : ℚ}, 0 ≤ l → l ^ 2 ≤ x → 0 ≤ u → x ≤ u ^ 2 →
      (l : ℝ) ≤ √(x : ℝ) ∧ √(x : ℝ) ≤ (u : ℝ) := by
    intro l u x h1 h2 h3 h4
    have h1' : (0 : ℝ) ≤ l := by exact_mod_cast h1
    have h3' : (0 : ℝ) ≤ u := by exact_mod_cast h3
    have h2' : (l : ℝ) ^ 2 ≤ x := by exact_mod_cast h2
    have h4' : (x : ℝ) ≤ (u : ℝ) ^ 2 := by exact_mod_cast h4
    exact ⟨Real.le_sqrt_of_sq_le h2', (Real.sqrt_le_left h3').mpr h4'⟩
  obtain ⟨a1, a2⟩ := br hal hal2 hau hau2
  obtain ⟨s1, s2⟩ := br hsl hsl2 hsu hsu2
  have cast : ∀ {α σ : ℚ}, |d * α + σ - m| ≤ tol * (1 + m) →
      |(d : ℝ) * α + σ - m| ≤ tol * (1 + m) := by
    intro α σ h
    exact_mod_cast h
  -- the claimed distance at the extreme roots
  have e1 := abs_le.mp (cast n1)
  have e4 := abs_le.mp (cast n4)
  refine ⟨?_, fun x hx => ?_⟩
  · rw [hmr, abs_le]
    rcases le_total (0 : ℝ) d with h0 | h0
    · have l1 := mul_le_mul_of_nonneg_left a1 h0
      have l2 := mul_le_mul_of_nonneg_left a2 h0
      constructor <;> linarith [e1.1, e4.2]
    · have l1 := mul_le_mul_of_nonpos_left a1 h0
      have l2 := mul_le_mul_of_nonpos_left a2 h0
      constructor
      · linarith [(abs_le.mp (cast n3)).1]
      · linarith [(abs_le.mp (cast n2)).2]
  -- the point lies within `√(aᵀ Q a)` of the center along `a`
  · rw [Real.Ellipsoid.ofShape_eq hQ, Real.Ellipsoid.mem_toSet_iff_dot] at hx
    set ar : Fin n → ℝ := fun i => (a i : ℝ) with har
    set qr : Fin n → ℝ := fun i => (q i : ℝ) with hqr
    have h1 := hx ar
    have h2 : ar ⬝ᵥ (Q.map (Rat.cast : ℚ → ℝ) *ᵥ ar) = (S : ℝ) := by
      have e : Q.map (Rat.cast : ℚ → ℝ) *ᵥ ar = fun i => (((Q *ᵥ a) i : ℚ) : ℝ) := by
        funext i
        exact (RingHom.map_mulVec (Rat.castHom ℝ) Q a i).symm
      rw [e, hS]
      simp [dotProduct, har]
    have h3 : ar ⬝ᵥ (x - qr) = ar ⬝ᵥ x - ((a ⬝ᵥ q : ℚ) : ℝ) := by
      rw [dotProduct_sub]
      simp [dotProduct, har, hqr]
    have h4 : |ar ⬝ᵥ x - ((a ⬝ᵥ q : ℚ) : ℝ)| ≤ √(S : ℝ) := by
      rw [← h3, ← h2]
      exact h1
    have h5 := abs_sub_le (β : ℝ) (ar ⬝ᵥ x) ((a ⬝ᵥ q : ℚ) : ℝ)
    linarith

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
