module

public import CORALean.ContSet.Ellipsoid.Float.Operations.MeetHeld
public import CORALean.ContSet.Ellipsoid.Real.Theorems.MemToSetIffDot
public import CORALean.ContSet.Ellipsoid.Real.Theorems.OfShapeEq
public import CORALean.Global.LinProg.Certify.Theorems.NegativeDirectionEqNone
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An ellipsoid that weights prove to hold the common points holds them

## Inputs
* `R` – the ellipsoid that holds them: its shape matrix, the inverse and its center
* `Es` – the ellipsoids, each with its weight
* `Ss` – the strips `lo ≤ aᵀ x ≤ hi` as `(a, lo, hi)`, each with its weight
* `x` – a point

## Hypotheses
* `h` – the answer is `true`
* `hE` – the point lies in every ellipsoid
* `hS` – the point lies in every strip

## Conclusion
* the point lies in `R`
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix

variable {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The value of a form at `(1, x)`. -/
private noncomputable def Ellipsoid.aux_value (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ)
    (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, (Fin.cons 1 x : Fin (n + 1) → ℝ) i * (M i j : ℝ) * (Fin.cons 1 x : Fin (n + 1) → ℝ) j

/-- A linear form in `(1, x)`. -/
private theorem Ellipsoid.aux_cons (c : ℚ) (a : Fin n → ℚ) (x : Fin n → ℝ) :
    ∑ i, (Fin.cons 1 x : Fin (n + 1) → ℝ) i * ((Fin.cons c a : Fin (n + 1) → ℚ) i : ℝ) =
      c + ∑ i, (a i : ℝ) * x i := by
  simp [Fin.sum_univ_succ, mul_comm]

/-- The value of a product of linear forms. -/
private theorem Ellipsoid.aux_product (u v : Fin (n + 1) → ℚ) (x : Fin (n + 1) → ℝ) :
    ∑ i, ∑ j, x i * ((u i * v j : ℚ) : ℝ) * x j = (∑ i, x i * u i) * ∑ j, x j * v j := by
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by push_cast; ring

/-- The form of an ellipsoid is the quadratic form less one. -/
private theorem Ellipsoid.aux_form (P : Matrix (Fin n) (Fin n) ℚ) (q : Fin n → ℚ)
    (x : Fin n → ℝ) : -- --- CONCL ---
    aux_value (step_form P q) x =
      ∑ a, ∑ b, (x a - q a) * (P a b : ℝ) * (x b - q b) - 1 := by -- --- PROOF ---
  have hoff : ∀ a, ∑ i, (Fin.cons 1 x : Fin (n + 1) → ℝ) i * (step_offset q a i : ℝ) =
      x a - q a := fun a => by
    rw [step_offset, aux_cons]
    simp [apply_ite (Rat.cast : ℚ → ℝ)]
    ring
  set v : Fin (n + 1) → ℝ := Fin.cons 1 x with hv
  -- the one in the corner
  have hone : ∑ i, ∑ j, v i * ((if i = 0 ∧ j = 0 then (1 : ℚ) else 0 : ℚ) : ℝ) * v j = 1 := by
    simp [Fin.sum_univ_succ, hv]
  have hsum : ∑ i, ∑ j, v i *
      ((∑ a, ∑ b, step_offset q a i * P a b * step_offset q b j : ℚ) : ℝ) * v j =
        ∑ a, ∑ b, (x a - q a) * (P a b : ℝ) * (x b - q b) := by
    -- the sums over the entries of `P` outside
    have : ∀ a b, (x a - q a) * (P a b : ℝ) * (x b - q b) = ∑ i, ∑ j,
        v i * ((step_offset q a i * P a b * step_offset q b j : ℚ) : ℝ) * v j := fun a b => by
      rw [← hoff a, ← hoff b, mul_right_comm, Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by push_cast; ring
    simp only [this]
    push_cast
    simp only [Finset.mul_sum, Finset.sum_mul]
    -- four sums in another order
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
  rw [aux_value, ← hv, ← hsum]
  conv_rhs => rw [← hone, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [step_form]; push_cast; ring

/-- The form of a strip is the product of the distances from its sides. -/
private theorem Ellipsoid.aux_strip (s : (Fin n → ℚ) × ℚ × ℚ) (x : Fin n → ℝ) : -- --- CONCL ---
    aux_value (step_strip s) x = (∑ i, (s.1 i : ℝ) * x i - s.2.1) *
      (∑ i, (s.1 i : ℝ) * x i - s.2.2) := by -- --- PROOF ---
  have h1 := aux_product (Fin.cons (-s.2.1) s.1) (Fin.cons (-s.2.2) s.1) (Fin.cons 1 x)
  have h2 := aux_product (Fin.cons (-s.2.2) s.1) (Fin.cons (-s.2.1) s.1) (Fin.cons 1 x)
  rw [aux_cons, aux_cons] at h1 h2
  -- half of both orders
  have h : aux_value (step_strip s) x = (∑ i, ∑ j, (Fin.cons 1 x : Fin (n + 1) → ℝ) i *
      (((Fin.cons (-s.2.1) s.1 : Fin (n + 1) → ℚ) i *
        (Fin.cons (-s.2.2) s.1 : Fin (n + 1) → ℚ) j : ℚ) : ℝ) * (Fin.cons 1 x : Fin (n + 1) → ℝ) j +
      ∑ i, ∑ j, (Fin.cons 1 x : Fin (n + 1) → ℝ) i *
      (((Fin.cons (-s.2.2) s.1 : Fin (n + 1) → ℚ) i *
        (Fin.cons (-s.2.1) s.1 : Fin (n + 1) → ℚ) j : ℚ) : ℝ) *
          (Fin.cons 1 x : Fin (n + 1) → ℝ) j) / 2 := by
    rw [aux_value, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by rw [step_strip]; push_cast; ring
  rw [h, h1, h2]
  push_cast
  ring

/-- A sum of weighted forms that are at most zero is at most zero. -/
private theorem Ellipsoid.aux_weighted {α : Type*} (L : List (α × ℚ))
    (M : α → Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) (x : Fin n → ℝ)
    (h : ∀ e ∈ L, 0 ≤ e.2 ∧ aux_value (M e.1) x ≤ 0) : -- --- CONCL ---
    aux_value (fun i j => (L.map fun e => e.2 * M e.1 i j).sum) x ≤ 0 := by -- --- PROOF ---
  induction L with
  | nil => simp [aux_value]
  | cons e L ih =>
    have hs : aux_value (fun i j => ((e :: L).map fun e => e.2 * M e.1 i j).sum) x =
        e.2 * aux_value (M e.1) x +
          aux_value (fun i j => (L.map fun e => e.2 * M e.1 i j).sum) x := by
      simp only [aux_value, List.map_cons, List.sum_cons, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by push_cast; ring
    rw [hs]
    have h0 := h e (by simp)
    have := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℝ) ≤ e.2 by exact_mod_cast h0.1) h0.2
    linarith [ih fun e' he => h e' (by simp [he])]

/-- The inverse applied: `Q P y = y`. -/
private theorem Ellipsoid.aux_inverse {Q P : Matrix (Fin n) (Fin n) ℚ}
    (h : step_inverse Q P = true) (y : Fin n → ℝ) : -- --- CONCL ---
    Q.map (Rat.cast : ℚ → ℝ) *ᵥ (P.map (Rat.cast : ℚ → ℝ) *ᵥ y) = y := by -- --- PROOF ---
  simp only [step_inverse, Bool.and_eq_true, decide_eq_true_eq] at h
  have : Q.map (Rat.cast : ℚ → ℝ) * P.map (Rat.cast : ℚ → ℝ) = 1 := by
    ext i k
    have := congrArg (Rat.cast : ℚ → ℝ) (h.2 i k)
    push_cast [apply_ite (Rat.cast : ℚ → ℝ)] at this
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  rw [mulVec_mulVec, this, one_mulVec]

/-- A point of an ellipsoid has a form of at most zero. -/
private theorem Ellipsoid.aux_mem {Q P : Matrix (Fin n) (Fin n) ℚ} {q : Fin n → ℚ}
    (h : step_inverse Q P = true) {E : Real.Ellipsoid n} (hQ : E.Q = Q.map (Rat.cast : ℚ → ℝ))
    (hq : E.q = fun i => (q i : ℝ)) {x : Fin n → ℝ} (hx : x ∈ E.toSet) : -- --- CONCL ---
    aux_value (step_form P q) x ≤ 0 := by -- --- PROOF ---
  -- along the direction `P (x - q)` both sides are the quadratic form
  set y : Fin n → ℝ := x - E.q with hy
  have hdot := (Real.Ellipsoid.mem_toSet_iff_dot E x).mp hx (P.map (Rat.cast : ℚ → ℝ) *ᵥ y)
  rw [← hy, hQ, aux_inverse h] at hdot
  set f := (P.map (Rat.cast : ℚ → ℝ) *ᵥ y) ⬝ᵥ y with hf
  have hval : aux_value (step_form P q) x = f - 1 := by
    have hsymm : ∀ a b, P a b = P b a := by
      simp only [step_inverse, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1
    rw [aux_form, hf]
    simp only [dotProduct, mulVec, Matrix.map_apply, Finset.sum_mul, hy, hq, Pi.sub_apply]
    rw [Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hsymm]; ring
  rw [hval]
  by_contra hcon
  -- a number above one exceeds its root
  have h1 : 1 < f := by linarith
  have := (le_abs_self f).trans hdot
  have hs := (Real.le_sqrt' (by linarith)).mp this
  nlinarith


-- =======================================  MAIN THEOREM  ======================================= --

theorem Ellipsoid.meetHeld_sound
    {R : Matrix (Fin n) (Fin n) ℚ × Matrix (Fin n) (Fin n) ℚ × (Fin n → ℚ)}
    {Es : List ((Matrix (Fin n) (Fin n) ℚ × Matrix (Fin n) (Fin n) ℚ × (Fin n → ℚ)) × ℚ)}
    {Ss : List (((Fin n → ℚ) × ℚ × ℚ) × ℚ)} (h : Ellipsoid.meetHeld R Es Ss = true)
    {x : Fin n → ℝ}
    (hE : ∀ e ∈ Es, ∃ E : Real.Ellipsoid n, E.Q = e.1.1.map (Rat.cast : ℚ → ℝ) ∧
      (E.q = fun i => (e.1.2.2 i : ℝ)) ∧ x ∈ E.toSet)
    (hS : ∀ s ∈ Ss, (s.1.2.1 : ℝ) ≤ ∑ i, (s.1.1 i : ℝ) * x i ∧
      ∑ i, (s.1.1 i : ℝ) * x i ≤ s.1.2.2) : -- --- CONCL ---
    x ∈ (Real.Ellipsoid.ofShape (R.1.map (Rat.cast : ℚ → ℝ))
      fun i => (R.2.2 i : ℝ)).toSet := by -- --- PROOF ---
  simp only [Ellipsoid.meetHeld, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨hR, hEs⟩, hSs⟩, hsymm⟩, hpsd⟩, hD⟩ := h
  obtain ⟨hDs, hD⟩ := hD
  -- the weighted forms at `x`
  have h1 := aux_weighted Es (fun E => step_form E.2.1 E.2.2) x fun e he => by
    obtain ⟨E, hQ, hq, hx⟩ := hE e he
    exact ⟨(hEs e he).2, aux_mem (hEs e he).1 hQ hq hx⟩
  have h2 := aux_weighted Ss step_strip x fun s hs => ⟨hSs s hs, by
    rw [aux_strip]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith [(hS s hs).1]) (by linarith [(hS s hs).2])⟩
  have h3 := negativeDirection_eq_none hDs hD (Fin.cons 1 x)
  have hform : aux_value (step_form R.2.1 R.2.2) x ≤ 0 := by
    have hsplit : ∑ i, ∑ j, (Fin.cons 1 x : Fin (n + 1) → ℝ) i *
        (((Es.map fun E => E.2 * step_form E.1.2.1 E.1.2.2 i j).sum +
          (Ss.map fun s => s.2 * step_strip s.1 i j).sum - step_form R.2.1 R.2.2 i j : ℚ) : ℝ) *
          (Fin.cons 1 x : Fin (n + 1) → ℝ) j =
        aux_value (fun i j => (Es.map fun E => E.2 * step_form E.1.2.1 E.1.2.2 i j).sum) x +
          aux_value (fun i j => (Ss.map fun s => s.2 * step_strip s.1 i j).sum) x -
            aux_value (step_form R.2.1 R.2.2) x := by
      simp only [aux_value, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by push_cast; ring
    linarith [hsplit ▸ h3]
  -- the shape matrix of `R`
  have hQ : (R.1.map (Rat.cast : ℚ → ℝ)).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun l => ?_
    · ext i j
      simp [Matrix.conjTranspose_apply, hsymm i j]
    · simpa [dotProduct, mulVec, Finset.mul_sum, mul_assoc] using
        negativeDirection_eq_none hsymm hpsd l
  rw [Real.Ellipsoid.ofShape_eq hQ, Real.Ellipsoid.mem_toSet_iff_dot]
  intro l
  set y : Fin n → ℝ := x - fun i => (R.2.2 i : ℝ) with hy
  set A := R.1.map (Rat.cast : ℚ → ℝ)
  set w := R.2.1.map (Rat.cast : ℚ → ℝ) *ᵥ y with hw
  have hAw : A *ᵥ w = y := aux_inverse hR y
  -- the quadratic form is at most one
  have hle : w ⬝ᵥ (A *ᵥ w) ≤ 1 := by
    have hs : ∀ a b, R.2.1 a b = R.2.1 b a := by
      simp only [step_inverse, Bool.and_eq_true, decide_eq_true_eq] at hR
      exact hR.1
    rw [aux_form] at hform
    have : w ⬝ᵥ y = ∑ a, ∑ b, (x a - R.2.2 a) * (R.2.1 a b : ℝ) * (x b - R.2.2 b) := by
      simp only [hw, dotProduct, mulVec, Matrix.map_apply, Finset.sum_mul, hy, Pi.sub_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hs]; ring
    rw [hAw, this]
    linarith
  -- the inequality of Cauchy and Schwarz for the form of `A`
  have hcs : (l ⬝ᵥ (A *ᵥ w)) ^ 2 ≤ (l ⬝ᵥ (A *ᵥ l)) * (w ⬝ᵥ (A *ᵥ w)) := by
    have hq : ∀ t : ℝ, 0 ≤ (w ⬝ᵥ (A *ᵥ w)) * (t * t) + (2 * (l ⬝ᵥ (A *ᵥ w))) * t +
        l ⬝ᵥ (A *ᵥ l) := fun t => by
      have h0 := hQ.dotProduct_mulVec_nonneg (l + t • w)
      have hs : w ⬝ᵥ (A *ᵥ l) = l ⬝ᵥ (A *ᵥ w) := by
        rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
        congr 2
        ext i j
        simp [A, hsymm i j]
      simp only [star_trivial, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, hs] at h0
      linarith
    have := discrim_le_zero hq
    rw [discrim] at this
    nlinarith
  show |l ⬝ᵥ y| ≤ _
  rw [← hAw]
  refine Real.abs_le_sqrt (hcs.trans ?_)
  exact mul_le_of_le_one_right (by simpa using hQ.dotProduct_mulVec_nonneg l) hle

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
