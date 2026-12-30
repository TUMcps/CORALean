module

public import CORALean.ContDynamics.LinearSysDT.Operations.CheckArxModel
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# An accepted model satisfies its recursion on every run of the system, up to the tolerance

## Inputs
* `tol` – tolerance
* `A` – state matrix
* `B` – input matrix
* `C` – output matrix
* `D` – feedthrough matrix
* `Abar` – coefficients of the outputs
* `Bbar` – coefficients of the inputs
* `x` – states of a run
* `u` – its inputs
* `y` – its outputs

## Hypotheses
* `h` – the check accepts
* `hx` – `x` is a run of the system under the inputs `u`
* `hy` – `y` are its outputs

## Conclusion
* at every time, the output of the run differs from what the model gives on the earlier outputs and
  inputs by at most `tol` times the 1-norms of the state `p` steps before and of the inputs since
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Matrix

variable {n m q p : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A matrix over ℚ read over ℝ. -/
private noncomputable def aux_real {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℚ) :
    Matrix (Fin a) (Fin b) ℝ :=
  M.map (Rat.castHom ℝ)

/-- The product of an entrywise small matrix and a vector. -/
private theorem aux_small {a b : ℕ} {M : Matrix (Fin a) (Fin b) ℚ} {tol : ℚ}
    (h : ∀ i j, |M i j| ≤ tol) (v : Fin b → ℝ) (i : Fin a) : -- --- CONCL ---
    |(aux_real M *ᵥ v) i| ≤ tol * ∑ j, |v j| := by -- --- PROOF ---
  rw [Finset.mul_sum]
  show |∑ j, aux_real M i j * v j| ≤ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  simp only [aux_real, Matrix.map_apply, Rat.coe_castHom]
  exact_mod_cast h i j

/-- The state `k` steps after `s`. -/
private theorem aux_state {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ} (hx : ∀ k, x (k + 1) = A *ᵥ x k + B *ᵥ u k)
    (s k : ℕ) : -- --- CONCL ---
    x (s + k) = A ^ k *ᵥ x s
      + ∑ l ∈ Finset.range k, (A ^ l * B) *ᵥ u (s + k - 1 - l) := by -- --- PROOF ---
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, hx, ih, mulVec_add, mulVec_mulVec, ← pow_succ', Finset.sum_range_succ',
      add_assoc]
    congr 1
    rw [mulVec_sum, pow_zero, Matrix.one_mul]
    congr 1
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ',
        show s + k + 1 - 1 - (l + 1) = s + k - 1 - l by omega]


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearSysDT.checkArxModel_sound {tol : ℚ} {A : Matrix (Fin n) (Fin n) ℚ}
    {B : Matrix (Fin n) (Fin m) ℚ} {C : Matrix (Fin q) (Fin n) ℚ} {D : Matrix (Fin q) (Fin m) ℚ}
    {Abar : Fin p → Matrix (Fin q) (Fin q) ℚ} {Bbar : Fin (p + 1) → Matrix (Fin q) (Fin m) ℚ}
    (h : LinearSysDT.checkArxModel tol A B C D Abar Bbar = true)
    {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ} {y : ℕ → Fin q → ℝ}
    (hx : ∀ k, x (k + 1) = A.map (Rat.castHom ℝ) *ᵥ x k + B.map (Rat.castHom ℝ) *ᵥ u k)
    (hy : ∀ k, y k = C.map (Rat.castHom ℝ) *ᵥ x k + D.map (Rat.castHom ℝ) *ᵥ u k) : -- --- CONCL ---
    ∀ k o, |y (k + p) o - (∑ i : Fin p, ((Abar i).map (Rat.castHom ℝ) *ᵥ y (k + p - 1 - i)) o)
          - ∑ j : Fin (p + 1), ((Bbar j).map (Rat.castHom ℝ) *ᵥ u (k + p - j)) o|
        ≤ tol * ((∑ s, |x k s|) + ∑ j : Fin (p + 1), ∑ s, |u (k + p - j) s|) := by -- --- PROOF ---
  intro k o
  obtain ⟨hF, hG⟩ := of_decide_eq_true h
  -- the output `l` steps after `k`: free response and Markov parameters
  have hout : ∀ l ≤ p, y (k + l) = aux_real (C * A ^ l) *ᵥ x k
      + ∑ j ∈ Finset.range (l + 1),
          aux_real (LinearSysDT.step_markov A B C D j) *ᵥ u (k + l - j) := by
    intro l _
    have hs := aux_state (A := aux_real A) (B := aux_real B) hx k l
    have hpow : ∀ e, aux_real A ^ e = aux_real (A ^ e) := fun e =>
      (map_pow (Rat.castHom ℝ).mapMatrix A e).symm
    have hmul : ∀ {a b c : ℕ} (M : Matrix (Fin a) (Fin b) ℚ) (N : Matrix (Fin b) (Fin c) ℚ),
        aux_real M * aux_real N = aux_real (M * N) := fun M N => (Matrix.map_mul).symm
    rw [hy, hs]
    show aux_real C *ᵥ _ + aux_real D *ᵥ _ = _
    rw [mulVec_add, mulVec_mulVec, hpow, hmul, add_assoc, Finset.sum_range_succ', mulVec_sum]
    congr 1
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [mulVec_mulVec, hpow, hmul, hmul, ← Matrix.mul_assoc,
        show k + l - (j + 1) = k + l - 1 - j by omega]
      rfl
  -- the recursion of the model on these outputs
  have hmodel : (∑ i : Fin p, aux_real (Abar i) *ᵥ y (k + p - 1 - i))
      = aux_real (∑ i : Fin p, Abar i * (C * A ^ (p - 1 - (i : ℕ)))) *ᵥ x k
        + ∑ j ∈ Finset.range (p + 1), aux_real (∑ i : Fin p, if (i : ℕ) + 1 ≤ j then
            Abar i * LinearSysDT.step_markov A B C D (j - 1 - i) else 0) *ᵥ u (k + p - j) := by
    have hsum : ∀ {a b : ℕ} (M : Fin p → Matrix (Fin a) (Fin b) ℚ) (v : Fin b → ℝ),
        aux_real (∑ i, M i) *ᵥ v = ∑ i, aux_real (M i) *ᵥ v := fun M v => by
      rw [show aux_real (∑ i, M i) = ∑ i, aux_real (M i) from
        map_sum (Rat.castHom ℝ).toAddMonoidHom.mapMatrix M Finset.univ, Matrix.sum_mulVec]
    simp only [hsum]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (i : ℕ) < p := i.isLt
    have hk : k + p - 1 - (i : ℕ) = k + (p - 1 - i) := by omega
    rw [hk, hout _ (by omega), mulVec_add, mulVec_mulVec, mulVec_sum]
    have hmul : ∀ {a b c : ℕ} (M : Matrix (Fin a) (Fin b) ℚ) (N : Matrix (Fin b) (Fin c) ℚ),
        aux_real M * aux_real N = aux_real (M * N) := fun M N => (Matrix.map_mul).symm
    rw [hmul]
    congr 1
    -- the lags `j` of the model are those of the earlier output, shifted by `i + 1`
    have hsplit : p + 1 = ((i : ℕ) + 1) + (p - 1 - i + 1) := by omega
    conv_rhs => rw [hsplit, Finset.sum_range_add]
    rw [Finset.sum_eq_zero (s := Finset.range ((i : ℕ) + 1)), zero_add]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [if_pos (by omega), mulVec_mulVec, hmul,
        show (i : ℕ) + 1 + j - 1 - i = j by omega,
        show k + p - ((i : ℕ) + 1 + j) = k + (p - 1 - i) - j by omega]
    · intro j hj
      have := Finset.mem_range.mp hj
      rw [if_neg (by omega), show aux_real (0 : Matrix (Fin q) (Fin m) ℚ) = 0 from
        Matrix.map_zero _ (map_zero _), zero_mulVec]
  -- the residual
  have hres : y (k + p) - (∑ i : Fin p, aux_real (Abar i) *ᵥ y (k + p - 1 - i))
        - ∑ j : Fin (p + 1), aux_real (Bbar j) *ᵥ u (k + p - j)
      = aux_real (C * A ^ p - ∑ i : Fin p, Abar i * (C * A ^ (p - 1 - (i : ℕ)))) *ᵥ x k
        + ∑ j : Fin (p + 1), aux_real (LinearSysDT.step_markov A B C D j - (∑ i : Fin p,
            if (i : ℕ) + 1 ≤ j then Abar i * LinearSysDT.step_markov A B C D (j - 1 - i) else 0)
            - Bbar j) *ᵥ u (k + p - j) := by
    have hsub : ∀ {a b : ℕ} (M N : Matrix (Fin a) (Fin b) ℚ),
        aux_real (M - N) = aux_real M - aux_real N := fun M N =>
      Matrix.map_sub _ (map_sub (Rat.castHom ℝ)) M N
    simp only [hsub, sub_mulVec, Finset.sum_sub_distrib]
    rw [hmodel, hout p le_rfl, ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
    abel
  -- one output: free response and the responses of the lags, each small
  have hres := congrFun hres o
  simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply] at hres
  change |y (k + p) o - (∑ i : Fin p, (aux_real (Abar i) *ᵥ y (k + p - 1 - i)) o)
      - ∑ j : Fin (p + 1), (aux_real (Bbar j) *ᵥ u (k + p - j)) o| ≤ _
  rw [hres, mul_add]
  refine (abs_add_le _ _).trans (add_le_add (aux_small hF _ _) ?_)
  exact ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ => aux_small (hG j) _ _)).trans_eq (Finset.mul_sum _ _ _).symm

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
