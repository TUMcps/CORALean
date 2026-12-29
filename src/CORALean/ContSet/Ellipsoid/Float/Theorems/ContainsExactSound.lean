module

public import CORALean.ContSet.Ellipsoid.Float.Operations.ContainsExact
public import CORALean.ContSet.Ellipsoid.Float.Theorems.HoldsOffsetSound
public import CORALean.ContSet.Ellipsoid.Float.Theorems.HoldsShiftedSound
public import CORALean.ContSet.Ellipsoid.Real.Theorems.MemToSetIffDot
public import CORALean.ContSet.Ellipsoid.Real.Theorems.OfShapeEq

@[expose] public section

/-!
# A set that an ellipsoid is found to contain is contained

Whatever the tolerance the set lies in the ellipsoid of the shape matrix grown by it, which at
tolerance zero is the ellipsoid itself (`Ellipsoid.shapeQ_zero`).

## Inputs
* `tol` – tolerance
* `Q` – the shape matrix of the ellipsoid
* `S` – the shape matrix of the ellipsoid that is to be held, none for a point or a zonotope
* `d` – the center of the set less that of the ellipsoid
* `gs` – the generators of the zonotope
* `q` – the center of the ellipsoid
* `x` – factors of the generators
* `z` – a point of the ellipsoid of `S` about zero, zero if there is none

## Hypotheses
* `hS` – `S` is positive semi-definite, as the constructor of an ellipsoid checks up to rounding
* `h` – the answer is `true`
* `hx` – the factors are at most one in magnitude
* `hz` – `z` is such a point

## Conclusion
* the point of the set with these factors and `z` lies in the ellipsoid
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix

variable {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- Every direction is reached by the ellipsoid no less than by the set. -/
private theorem Ellipsoid.aux_corners {Q : Matrix (Fin n) (Fin n) ℚ}
    {S : Option (Matrix (Fin n) (Fin n) ℚ)}
    (hS : ∀ M ∈ S, (M.map (Rat.cast : ℚ → ℝ)).PosSemidef) (gs : List (Fin n → ℚ))
    (d : Fin n → ℚ) (h : Ellipsoid.step_corners Q S d gs = true) : -- --- CONCL ---
    (Q.map (Rat.cast : ℚ → ℝ)).PosSemidef ∧ ∀ (x : Fin gs.length → ℝ) (l : Fin n → ℝ),
      (∀ k, |x k| ≤ 1) → |(l ⬝ᵥ fun i => (d i : ℝ)) + ∑ k, x k * (l ⬝ᵥ fun i => (gs[k] i : ℝ))| +
        √(S.elim 0 fun M => l ⬝ᵥ (M.map (Rat.cast : ℚ → ℝ) *ᵥ l)) ≤
          √(l ⬝ᵥ (Q.map (Rat.cast : ℚ → ℝ) *ᵥ l)) := by -- --- PROOF ---
  induction gs generalizing d with
  | nil =>
    cases S with
    | none =>
      obtain ⟨hQ, h⟩ := Ellipsoid.holdsOffset_sound h
      exact ⟨hQ, fun x l _ => by simpa using Real.abs_le_sqrt (h l)⟩
    | some S =>
      obtain ⟨hQ, h⟩ := Ellipsoid.holdsShifted_sound (hS S rfl) h
      exact ⟨hQ, fun x l _ => by simpa using h l⟩
  | cons g gs ih =>
    simp only [Ellipsoid.step_corners, Bool.and_eq_true] at h
    obtain ⟨hQ, h1⟩ := ih _ h.1
    obtain ⟨-, h2⟩ := ih _ h.2
    refine ⟨hQ, fun x l hx => ?_⟩
    have h1 := h1 (fun k => x k.succ) l fun k => hx _
    have h2 := h2 (fun k => x k.succ) l fun k => hx _
    -- both ends of the first factor
    have e1 : (l ⬝ᵥ fun i => ((d + g) i : ℝ)) =
        (l ⬝ᵥ fun i => (d i : ℝ)) + l ⬝ᵥ fun i => (g i : ℝ) := by
      simp [dotProduct, mul_add, Finset.sum_add_distrib]
    have e2 : (l ⬝ᵥ fun i => ((d - g) i : ℝ)) =
        (l ⬝ᵥ fun i => (d i : ℝ)) - l ⬝ᵥ fun i => (g i : ℝ) := by
      simp [dotProduct, mul_sub, Finset.sum_sub_distrib]
    rw [e1] at h1
    rw [e2] at h2
    -- the first factor lies between its two ends
    have hsum : ∑ k : Fin (g :: gs).length, x k * (l ⬝ᵥ fun i => ((g :: gs)[k] i : ℝ)) =
        x ⟨0, by simp⟩ * (l ⬝ᵥ fun i => (g i : ℝ)) +
          ∑ k : Fin gs.length, x k.succ * (l ⬝ᵥ fun i => (gs[k] i : ℝ)) := by
      exact Fin.sum_univ_succ _
    rw [hsum]
    have hx0 := abs_le.mp (hx ⟨0, by simp⟩)
    set t := x ⟨0, by simp⟩
    set a := l ⬝ᵥ fun i => (d i : ℝ)
    set b := l ⬝ᵥ fun i => (g i : ℝ)
    set r := ∑ k : Fin gs.length, x k.succ * (l ⬝ᵥ fun i => (gs[k] i : ℝ))
    rw [← le_sub_iff_add_le] at h1 h2 ⊢
    obtain ⟨h1l, h1u⟩ := abs_le.mp h1
    obtain ⟨h2l, h2u⟩ := abs_le.mp h2
    refine abs_le.mpr ⟨?_, ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left h1l (by linarith : 0 ≤ (1 + t) / 2),
        mul_le_mul_of_nonneg_left h2l (by linarith : 0 ≤ (1 - t) / 2)]
    · nlinarith [mul_le_mul_of_nonneg_left h1u (by linarith : 0 ≤ (1 + t) / 2),
        mul_le_mul_of_nonneg_left h2u (by linarith : 0 ≤ (1 - t) / 2)]


-- =======================================  MAIN THEOREM  ======================================= --

theorem Ellipsoid.containsExact_sound {tol : ℚ} {Q : Matrix (Fin n) (Fin n) ℚ}
    {S : Option (Matrix (Fin n) (Fin n) ℚ)} {d : Fin n → ℚ} {gs : List (Fin n → ℚ)}
    (hS : ∀ M ∈ S, ((Ellipsoid.shapeQ 0 M).map (Rat.cast : ℚ → ℝ)).PosSemidef)
    (h : Ellipsoid.containsExact tol Q S d gs = true) (q : Fin n → ℝ) {x : Fin gs.length → ℝ}
    (hx : ∀ k, |x k| ≤ 1) {z : Fin n → ℝ}
    (hz : z ∈ (S.map (Ellipsoid.shapeQ 0)).elim {0} fun M =>
      (Real.Ellipsoid.ofShape (M.map (Rat.cast : ℚ → ℝ)) 0).toSet) : -- --- CONCL ---
    (fun i => q i + d i + ∑ k, x k * (gs[k] i : ℝ) + z i) ∈
      (Real.Ellipsoid.ofShape ((Ellipsoid.shapeQ tol Q).map (Rat.cast : ℚ → ℝ))
        q).toSet := by -- --- PROOF ---
  have hS : ∀ M ∈ S.map (Ellipsoid.shapeQ 0), (M.map (Rat.cast : ℚ → ℝ)).PosSemidef := by
    simpa using hS
  obtain ⟨hQ, h⟩ := Ellipsoid.aux_corners hS gs d h
  generalize S.map (Ellipsoid.shapeQ 0) = S at hS h hz
  rw [Real.Ellipsoid.ofShape_eq hQ, Real.Ellipsoid.mem_toSet_iff_dot]
  intro l
  -- how far `z` reaches along `l`
  have hzl : |l ⬝ᵥ z| ≤ √(S.elim 0 fun M => l ⬝ᵥ (M.map (Rat.cast : ℚ → ℝ) *ᵥ l)) := by
    cases S with
    | none =>
      have : z = 0 := hz
      simp [this]
    | some S =>
      simp only [Option.elim_some] at hz ⊢
      rw [Real.Ellipsoid.ofShape_eq (hS S rfl), Real.Ellipsoid.mem_toSet_iff_dot] at hz
      simpa using hz l
  -- the point along `l`, generator by generator
  have he : (l ⬝ᵥ ((fun i => q i + d i + ∑ k, x k * (gs[k] i : ℝ) + z i) - q)) =
      ((l ⬝ᵥ fun i => (d i : ℝ)) + ∑ k, x k * (l ⬝ᵥ fun i => (gs[k] i : ℝ))) + l ⬝ᵥ z := by
    simp only [dotProduct, Pi.sub_apply, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ∑ k, x k * (l i * (gs[k] i : ℝ)) = l i * ∑ k, x k * (gs[k] i : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [this]
    ring
  show |l ⬝ᵥ (_ - q)| ≤ _
  rw [he]
  exact (abs_add_le _ _).trans ((add_le_add_right hzl _).trans (h x l hx))

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
