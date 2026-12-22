module

public import CORALean.NN.Operations.WeakDualBound
public import CORALean.NN.Theorems.Basic

@[expose] public section

/-!
# Weak duality on the box of the factors, at any multipliers

The bound `weakDualBound` is at most the form at every `β` in `[-1, 1]` that meets the rows,
whatever the multipliers at least zero.

## Inputs
* `w` – the coefficients of the form, between two floats
* `rows` – the rows, each its multiplier, its coefficients and its offset
* `w'` – the exact coefficients
* `β` – the factors

## Hypotheses
* `hw` – the floats hold the coefficients
* `hβ` – the factors lie in `[-1, 1]`
* `hr` – a row's multiplier is at least zero, and the factors meet the row

## Conclusion
* the bound is at most the form
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {q : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A form is at least minus the 1-norm of its coefficients on the box. -/
private theorem aux_norm {c : Fin q → ℝ} {I : Fin q → Bracket 𝕋} (h : ∀ g, (I g).Holds (c g))
    {β : Fin q → ℝ} (hβ : ∀ g, |β g| ≤ 1) : -- --- CONCL ---
    -toReal (sumUp fun g => (I g).abs.hi) ≤ ∑ g, c g * β g := by -- --- PROOF ---
  have h1 : |∑ g, c g * β g| ≤ ∑ g, toReal (I g).abs.hi := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g _ => ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hβ g)).trans (h g).abs.2
  linarith [(abs_le.mp h1).1, sum_le_sumUp fun g => (I g).abs.hi]

/-- The bound with the rows as an array. -/
private theorem aux_rows (w : Fin q → Bracket 𝕋) (R : Array (𝕋 × (Fin q → Bracket 𝕋) × 𝕋))
    {w' β : Fin q → ℝ} (hw : ∀ g, (w g).Holds (w' g)) (hβ : ∀ g, |β g| ≤ 1)
    (hR : ∀ r : Fin R.size, 0 ≤ toReal R[r].1 ∧ ∃ C : Fin q → ℝ, (∀ g, (R[r].2.1 g).Holds (C g)) ∧
      ∑ g, C g * β g ≤ toReal R[r].2.2) : -- --- CONCL ---
    let s : Fin q → Bracket 𝕋 := fun g =>
      w g + Bracket.sum fun r : Fin R.size => Bracket.point R[r].1 * R[r].2.1 g
    toReal (subDown (neg (sumUp (Vector.ofFn fun g => (s g).abs.hi).get))
      (sumUp fun r : Fin R.size => mulUp R[r].1 R[r].2.2)) ≤ ∑ g, w' g * β g := by -- --- PROOF ---
  intro s
  choose hpos C hC hle using hR
  -- the Lagrangian on the box
  have hs := aux_norm (I := s) (c := fun g => w' g + ∑ r, toReal R[r].1 * C r g)
    (fun g => (hw g).add (Bracket.holds_sum fun r => (Bracket.holds_point _).mul (hC r g))) hβ
  have hsw : ∑ g, (w' g + ∑ r, toReal R[r].1 * C r g) * β g =
      ∑ g, w' g * β g + ∑ r, toReal R[r].1 * ∑ g, C r g * β g := by
    simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  -- the rows' share
  have hd : ∑ r, toReal R[r].1 * ∑ g, C r g * β g ≤
      toReal (sumUp fun r : Fin R.size => mulUp R[r].1 R[r].2.2) :=
    (Finset.sum_le_sum fun r _ => (mul_le_mul_of_nonneg_left (hle r) (hpos r)).trans
      (mul_le_mulUp _ _)).trans (sum_le_sumUp _)
  rw [hsw] at hs
  refine (subDown_le_sub _ _).trans ?_
  have hv : (Vector.ofFn fun g => (s g).abs.hi).get = fun g => (s g).abs.hi := by
    funext g
    simp [Vector.get]
  rw [toReal_neg, hv]
  linarith


-- =======================================  MAIN THEOREM  ======================================= --

theorem weakDualBound_le (w : Fin q → Bracket 𝕋) (rows : List (𝕋 × (Fin q → Bracket 𝕋) × 𝕋))
    {w' β : Fin q → ℝ} (hw : ∀ g, (w g).Holds (w' g)) (hβ : ∀ g, |β g| ≤ 1)
    (hr : ∀ R ∈ rows, 0 ≤ toReal R.1 ∧ ∃ C : Fin q → ℝ, (∀ g, (R.2.1 g).Holds (C g)) ∧
      ∑ g, C g * β g ≤ toReal R.2.2) : -- --- CONCL ---
    toReal (weakDualBound w rows) ≤ ∑ g, w' g * β g := by -- --- PROOF ---
  rw [weakDualBound, toReal_maximum]
  refine max_le ?_ (by rw [toReal_neg]; exact aux_norm hw hβ)
  exact aux_rows w rows.toArray hw hβ fun r => hr _ (List.mem_toArray.mp (Array.getElem_mem _))

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
