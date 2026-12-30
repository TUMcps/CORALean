module

public import CORALean.ContSet.Zonotope.Float.Operations.CheckCapsule
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A capsule that passes the check holds the zonotope

## Inputs
* `tol` – tolerance
* `r` – the claimed radius
* `c` – the center or constant
* `cc` – center of the capsule
* `g` – half of its segment
* `G` – the generators
* `β` – the factors or the offset

## Hypotheses
* `h` – the check passes
* `hβ` – every factor is at most 1 in magnitude

## Conclusion
* every point of the zonotope has a point of the segment `cc ± g` within the squared distance
  `r² (1 + tol) + tol`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix

variable {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

private theorem Zonotope.aux_capsule {cc g : Fin n → ℚ} {bound : ℚ} (gs : List (Fin n → ℚ))
    (v : Fin n → ℚ) (h : Zonotope.step_vertices cc g bound v gs = true)
    (w : Fin n → ℝ) (β : Fin gs.length → ℝ) (hβ : ∀ j, |β j| ≤ 1)
    (hw : w = (fun i => (v i : ℝ)) + ∑ j, β j • fun i => (gs[j] i : ℝ)) : -- --- CONCL ---
    ∃ t : ℝ, |t| ≤ 1 ∧ (w - (fun i => (cc i : ℝ)) - t • fun i => (g i : ℝ)) ⬝ᵥ
      (w - (fun i => (cc i : ℝ)) - t • fun i => (g i : ℝ)) ≤ (bound : ℝ) := by -- --- PROOF ---
  -- generator by generator: a factor lies between its two ends
  induction gs generalizing v w with
  | nil =>
    -- one vertex: its projection onto the segment
    simp only [Zonotope.step_vertices, Zonotope.step_segmentDist, decide_eq_true_eq] at h
    set t : ℚ := max (-1) (min 1 ((v - cc) ⬝ᵥ g / (g ⬝ᵥ g))) with ht
    have ht1 : |t| ≤ 1 := abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    refine ⟨t, by exact_mod_cast ht1, ?_⟩
    have e : w - (fun i => (cc i : ℝ)) - (t : ℝ) • (fun i => (g i : ℝ)) =
        fun i => (((v - cc - t • g) i : ℚ) : ℝ) := by
      funext i
      simp [hw]
    -- squared norms of rational vectors
    have e2 : ∀ u : Fin n → ℚ, ((fun i => (u i : ℝ)) ⬝ᵥ fun i => (u i : ℝ)) =
        ((u ⬝ᵥ u : ℚ) : ℝ) := fun u => by
      simp [dotProduct]
    rw [e, e2]
    exact_mod_cast h
  | cons a gs ih =>
    simp only [Zonotope.step_vertices, Bool.and_eq_true] at h
    set rest : Fin n → ℝ := ∑ j : Fin gs.length, β j.succ • fun i => (gs[j] i : ℝ) with hrest
    have hw' : w = (fun i => (v i : ℝ)) + (β ⟨0, by simp⟩ • (fun i => (a i : ℝ)) + rest) := by
      rw [hw]
      congr 1
      exact Fin.sum_univ_succ (fun j : Fin (gs.length + 1) => β j • fun i => ((a :: gs)[j] i : ℝ))
    obtain ⟨t1, ht1, h1⟩ := ih (v + a) h.1 ((fun i => ((v + a) i : ℝ)) + rest)
      (fun j => β j.succ) (fun j => hβ _) rfl
    obtain ⟨t2, ht2, h2⟩ := ih (v - a) h.2 ((fun i => ((v - a) i : ℝ)) + rest)
      (fun j => β j.succ) (fun j => hβ _) rfl
    -- the parameter of the segment is the combination of the two ends
    have hx := abs_le.mp (hβ ⟨0, by simp⟩)
    set s := β ⟨0, by simp⟩
    set p := (1 + s) / 2 with hp
    have hp0 : 0 ≤ p := by simp only [hp]; linarith
    have hq0 : 0 ≤ 1 - p := by simp only [hp]; linarith
    refine ⟨p * t1 + (1 - p) * t2, ?_, ?_⟩
    · refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hp0, abs_of_nonneg hq0]
      nlinarith [mul_le_mul_of_nonneg_left ht1 hp0, mul_le_mul_of_nonneg_left ht2 hq0]
    · set u1 := (fun i => ((v + a) i : ℝ)) + rest - (fun i => (cc i : ℝ)) - t1 • fun i => (g i : ℝ)
        with hu1
      set u2 := (fun i => ((v - a) i : ℝ)) + rest - (fun i => (cc i : ℝ)) - t2 • fun i => (g i : ℝ)
        with hu2
      have e : w - (fun i => (cc i : ℝ)) - (p * t1 + (1 - p) * t2) • (fun i => (g i : ℝ)) =
          p • u1 + (1 - p) • u2 := by
        funext i
        simp only [hw', hu1, hu2, hp, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Rat.cast_add, Rat.cast_sub]
        ring
      rw [e]
      -- the squared norm is convex
      have conv : (p • u1 + (1 - p) • u2) ⬝ᵥ (p • u1 + (1 - p) • u2) ≤
          p * (u1 ⬝ᵥ u1) + (1 - p) * (u2 ⬝ᵥ u2) := by
        simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        nlinarith [mul_nonneg (mul_nonneg hp0 hq0) (mul_self_nonneg (u1 i - u2 i))]
      refine conv.trans ?_
      nlinarith [mul_le_mul_of_nonneg_left h1 hp0, mul_le_mul_of_nonneg_left h2 hq0]


-- =======================================  MAIN THEOREM  ======================================= --

theorem Zonotope.checkCapsule_sound {tol r : ℚ} {c cc g : Fin n → ℚ} {G : List (Fin n → ℚ)}
    (h : Zonotope.checkCapsule tol c G cc g r = true) (β : Fin G.length → ℝ)
    (hβ : ∀ j, |β j| ≤ 1) : -- --- CONCL ---
    let w : Fin n → ℝ := (fun i => (c i : ℝ)) + ∑ j, β j • fun i => (G[j] i : ℝ)
    ∃ t : ℝ, |t| ≤ 1 ∧ (w - (fun i => (cc i : ℝ)) - t • fun i => (g i : ℝ)) ⬝ᵥ
      (w - (fun i => (cc i : ℝ)) - t • fun i => (g i : ℝ)) ≤
        (r : ℝ) ^ 2 * (1 + tol) + tol := by -- --- PROOF ---
  intro w
  simp only [Zonotope.checkCapsule, Bool.and_eq_true] at h
  obtain ⟨t, ht, h1⟩ := Zonotope.aux_capsule G c h.2 w β hβ rfl
  refine ⟨t, ht, h1.trans_eq ?_⟩
  push_cast
  rfl

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
