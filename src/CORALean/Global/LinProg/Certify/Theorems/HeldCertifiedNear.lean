module

public import CORALean.Global.LinProg.Certify.Operations.HeldCertified
public import CORALean.Global.LinProg.Certify.Theorems.FactorCheckIff
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A set that is proved held is, up to the tolerance

## Inputs
* `S` – the set that is held
* `T` – the set that holds it
* `reach` – the tolerance, per coordinate
* `β` – the factors of `T` for the center of `S`
* `Γ` – the change of the factors of `T`, a list per factor of `S`
* `M` – the weights of the constraints of `S`, a row per coordinate
* `N` – the same, a row per constraint of `T`
* `P` – the same, a row per factor of `T`, for its upper bound
* `Q` – the same for its lower bound

## Hypotheses
* `hn` – both sets have the same dimension
* `h` – the answer is `true`

## Conclusion
* every point of `S` has a point of `T` that differs from it by at most `reach` in every coordinate
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open ExactConZonotope


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- On factors of `S` the weighted constraint rows sum up to the weighted offsets. -/
private theorem aux_weighted {S : ExactConZonotope} {x : Fin S.m → ℝ} (hx : S.IsFactor x)
    (W : Array (Array ℚ)) (i : ℕ) : -- --- CONCL ---
    ∑ l : Fin S.m, ((S.step_weighted W i (some l) : ℚ) : ℝ) * x l =
      ((S.step_weighted W i none : ℚ) : ℝ) := by -- --- PROOF ---
  simp only [ExactConZonotope.step_weighted, Option.elim_some, Option.elim_none]
  push_cast
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← hx.2 k k.isLt, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

/-- An affine function of factors is at most its constant plus the sum of its slopes. -/
private theorem aux_bound {m : ℕ} {x : Fin m → ℝ} (hx : ∀ j, |x j| ≤ 1) (a : ℝ) (g : Fin m → ℝ) :
    |a + ∑ l, g l * x l| ≤ |a| + ∑ l, |g l| := by
  refine (abs_add_le _ _).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans ?_))
  refine Finset.sum_le_sum fun l _ => ?_
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hx l)

/-- The same without the absolute value of the constant. -/
private theorem aux_upper {m : ℕ} {x : Fin m → ℝ} (hx : ∀ j, |x j| ≤ 1) (a : ℝ) (g : Fin m → ℝ) :
    a + ∑ l, g l * x l ≤ a + ∑ l, |g l| := by
  have h := aux_bound hx 0 g
  simp only [zero_add, abs_zero] at h
  exact add_le_add le_rfl ((le_abs_self _).trans h)

/-- The rows of `p` at the factors `β + Γ x`. -/
private theorem aux_map {m k : ℕ} (x : Fin m → ℝ) (p β : Fin k → ℝ) (Γ : Fin m → Fin k → ℝ) :
    ∑ j, p j * (β j + ∑ l, Γ l j * x l) =
      ∑ j, p j * β j + ∑ l, (∑ j, p j * Γ l j) * x l := by
  simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun l j => p j * Γ l j * x l)]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring)

/-- The map proves it. -/
private theorem aux_embeds {S T : ExactConZonotope} {reach β : Array ℚ}
    {Γ M N P Q : Array (Array ℚ)} (hn : S.n = T.n)
    (h : S.step_embeds T reach β Γ M N P Q = true) : -- --- CONCL ---
    ∀ p ∈ S.toSet, ∃ q ∈ T.toSet, ∀ i : Fin T.n,
      |q i - p (i.cast hn.symm)| ≤ ((reach.getD i 0 : ℚ) : ℝ) := by -- --- PROOF ---
  simp only [step_embeds, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.mem_finRange,
    true_implies, decide_eq_true_eq] at h
  obtain ⟨⟨hA, hbox⟩, hreach⟩ := h
  rintro _ ⟨x, hx, rfl⟩
  -- the factors of `T`
  let y : Fin T.m → ℝ := fun j => ((β.getD j 0 : ℚ) : ℝ) + ∑ l : Fin S.m, (entry Γ l j : ℝ) * x l
  refine ⟨T.point y, ⟨y, ⟨fun j => ?_, fun r hr => ?_⟩, rfl⟩, fun i => ?_⟩
  · -- each bound with its own multiple of the constraints
    have hP := aux_weighted hx P j
    have hQ := aux_weighted hx Q j
    have h1 := (Rat.cast_le (K := ℝ)).mpr (hbox j).1
    have h2 := (Rat.cast_le (K := ℝ)).mpr (hbox j).2
    push_cast at h1 h2
    have b1 := aux_upper hx.1 (((β.getD j 0 : ℚ) : ℝ) + (S.step_weighted P j none : ℚ))
      fun l => (entry Γ l j : ℝ) - (S.step_weighted P j (some l) : ℚ)
    have b2 := aux_upper hx.1 (-((β.getD j 0 : ℚ) : ℝ) + (S.step_weighted Q j none : ℚ))
      fun l => -(entry Γ l j : ℝ) - (S.step_weighted Q j (some l) : ℚ)
    -- the weighted rows cancel
    simp only [sub_mul, neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib] at b1 b2
    rw [hP] at b1
    rw [hQ] at b2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · -- the constraints of `T`
    obtain ⟨h0, h1⟩ := hA r hr
    have h0' := congrArg (Rat.cast : ℚ → ℝ) h0
    have h1' := fun l => congrArg (Rat.cast : ℚ → ℝ) (h1 l)
    push_cast at h0' h1'
    simp only [y]
    rw [aux_map x (fun j => (entry T.A r j : ℝ)) (fun j => ((β.getD j 0 : ℚ) : ℝ))
      fun l j => (entry Γ l j : ℝ), h0']
    simp_rw [h1']
    rw [aux_weighted hx N r]
    ring
  · -- the distance of the points
    have hi := (Rat.cast_le (K := ℝ)).mpr (hreach i)
    push_cast at hi
    refine le_trans (le_of_eq_of_le ?_ (aux_bound hx.1 _ _)) hi
    have hw := aux_weighted hx M i
    simp only [point, y, Fin.val_cast]
    rw [aux_map x (fun j => (entry T.G i j : ℝ)) (fun j => ((β.getD j 0 : ℚ) : ℝ))
      fun l j => (entry Γ l j : ℝ), ← hw]
    simp only [sub_mul, Finset.sum_sub_distrib]
    congr 1
    ring


-- =======================================  MAIN THEOREM  ======================================= --

theorem ExactConZonotope.heldCertified_near {S T : ExactConZonotope} {reach β : Array ℚ}
    {Γ M N P Q : Array (Array ℚ)} (hn : S.n = T.n)
    (h : S.heldCertified T reach β Γ M N P Q = true) :
    ∀ p ∈ S.toSet, ∃ q ∈ T.toSet, ∀ i : Fin T.n,
      |q i - p (i.cast hn.symm)| ≤ ((reach.getD i 0 : ℚ) : ℝ) :=
  aux_embeds hn h

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
