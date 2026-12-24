module

public import CORALean.Global.Float.SoundFloatArithmetic
public import CORALean.NN.Layers.Operations.ProductPlaneBackward
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# CROWN's step through a product holds for any planes

For operands in their box, the row on the operands with its constant is at most the row on the
products with the constant before, whichever planes below and above the products it reads.

## Inputs
* `L` – per product the slopes and the offset of a plane below
* `U` – the same of a plane above
* `l` – lower ends of the operands
* `u` – upper ends of the operands
* `Λ` – row on the outputs
* `c` – constant of the row
* `x` – the operands

## Hypotheses
* `hx` – the operands lie in their box
* `hL` – the planes `L` are below the products
* `hU` – the planes `U` are above them

## Conclusion
* the bound before the layer is at most the one after it
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float Float.FloatOps Float.SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The signed combination, rounded down. -/
private theorem aux_down (v s t : 𝕋) : -- --- CONCL ---
    toReal (step_signedDown v s t) ≤
      max (toReal v) 0 * toReal s + min (toReal v) 0 * toReal t := by -- --- PROOF ---
  have h1 := addDown_le_add (mulDown (maximum v zero) s) (mulDown (minimum v zero) t)
  have h2 := mulDown_le_mul (maximum v zero) s
  have h3 := mulDown_le_mul (minimum v zero) t
  rw [toReal_maximum, toReal_zero] at h2
  rw [toReal_minimum, toReal_zero] at h3
  exact h1.trans (by linarith)

/-- The signed combination, rounded up. -/
private theorem aux_up (v s t : 𝕋) : -- --- CONCL ---
    max (toReal v) 0 * toReal s + min (toReal v) 0 * toReal t ≤
      toReal (step_signedUp v s t) := by -- --- PROOF ---
  have h1 := add_le_addUp (mulUp (maximum v zero) s) (mulUp (minimum v zero) t)
  have h2 := mul_le_mulUp (maximum v zero) s
  have h3 := mul_le_mulUp (minimum v zero) t
  rw [toReal_maximum, toReal_zero] at h2
  rw [toReal_minimum, toReal_zero] at h3
  exact le_trans (by linarith) h1

/-- An entry of the row at its operand, up to its gap at the largest one. -/
private theorem aux_entry (v s t l u : 𝕋) {x : ℝ}
    (hx : toReal l ≤ x ∧ x ≤ toReal u) : -- --- CONCL ---
    toReal (step_signedDown v s t) * x ≤
      (max (toReal v) 0 * toReal s + min (toReal v) 0 * toReal t) * x +
        toReal (subUp (step_signedUp v s t) (step_signedDown v s t)) *
          toReal (maximum (absolute l) (absolute u)) := by -- --- PROOF ---
  have h1 := aux_down v s t
  have h2 := aux_up v s t
  have h3 := sub_le_subUp (step_signedUp v s t) (step_signedDown v s t)
  have h4 : |x| ≤ toReal (maximum (absolute l) (absolute u)) := by
    rw [toReal_maximum, toReal_absolute, toReal_absolute]
    exact abs_le_max_abs_abs hx.1 hx.2
  have h0 : max (toReal v) 0 * toReal s + min (toReal v) 0 * toReal t -
      toReal (step_signedDown v s t) ≤
        toReal (subUp (step_signedUp v s t) (step_signedDown v s t)) := by linarith
  have h5 := mul_le_mul h0 h4 (abs_nonneg x) ((sub_nonneg.mpr h1).trans h0)
  have h6 := neg_abs_le ((max (toReal v) 0 * toReal s + min (toReal v) 0 * toReal t -
    toReal (step_signedDown v s t)) * x)
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr h1)] at h6
  linarith


-- =======================================  MAIN THEOREM  ======================================= --

theorem productPlaneBackward_le (L U : Fin n → 𝕋 × 𝕋 × 𝕋) (l u Λ : Vec 𝕋 (n + n)) (c : 𝕋)
    {x : Vec ℝ (n + n)} (hx : ∀ k, toReal (l k) ≤ x k ∧ x k ≤ toReal (u k))
    (hL : ∀ i, toReal (L i).1 * x (Fin.castAdd n i) + toReal (L i).2.1 * x (Fin.natAdd n i) +
      toReal (L i).2.2 ≤ x (Fin.castAdd n i) * x (Fin.natAdd n i))
    (hU : ∀ i, x (Fin.castAdd n i) * x (Fin.natAdd n i) ≤ toReal (U i).1 * x (Fin.castAdd n i) +
      toReal (U i).2.1 * x (Fin.natAdd n i) + toReal (U i).2.2) : -- --- CONCL ---
    ∑ k, toReal ((productPlaneBackward L U l u Λ c).1 k) * x k +
        toReal (productPlaneBackward L U l u Λ c).2 ≤
      toReal c + ∑ i : Fin n, toReal (Λ (Fin.castAdd n i)) *
        (x (Fin.castAdd n i) * x (Fin.natAdd n i)) := by -- --- PROOF ---
  have get : ∀ {N : ℕ} (f : Fin N → 𝕋) (k : Fin N), (Vector.ofFn f).get k = f k := fun f k => by
    rw [Vector.get]; simp
  simp only [productPlaneBackward, get]
  -- the constant and the gaps
  set o := sumDown fun i => step_signedDown (Λ (Fin.castAdd n i)) (L i).2.2 (U i).2.2
  have ho := sumDown_le_sum fun i => step_signedDown (Λ (Fin.castAdd n i)) (L i).2.2 (U i).2.2
  have ho' := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    aux_down (Λ (Fin.castAdd n i)) (L i).2.2 (U i).2.2
  have h1 := addDown_le_add c o
  refine le_trans (add_le_add_right (subDown_le_sub _ _) _) ?_
  have hg := le_dotUp (fun k => subUp
      ((Fin.addCases (fun i => step_signedUp (Λ (Fin.castAdd n i)) (L i).1 (U i).1)
        (fun i => step_signedUp (Λ (Fin.castAdd n i)) (L i).2.1 (U i).2.1) : Vec 𝕋 (n + n)) k)
      ((Fin.addCases (fun i => step_signedDown (Λ (Fin.castAdd n i)) (L i).1 (U i).1)
        (fun i => step_signedDown (Λ (Fin.castAdd n i)) (L i).2.1 (U i).2.1) : Vec 𝕋 (n + n)) k))
    fun k => maximum (absolute (l k)) (absolute (u k))
  rw [Fin.sum_univ_add] at hg ⊢
  -- the halves of the operands
  simp only [Fin.addCases_left, Fin.addCases_right] at hg ⊢
  -- the entries of the row, operand by operand
  have ha := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    aux_entry (Λ (Fin.castAdd n i)) (L i).1 (U i).1 _ _ (hx (Fin.castAdd n i))
  have hb := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    aux_entry (Λ (Fin.castAdd n i)) (L i).2.1 (U i).2.1 _ _ (hx (Fin.natAdd n i))
  rw [Finset.sum_add_distrib] at ha hb
  -- the planes, by the sign of the row
  have hp : ∑ i : Fin n, ((max (toReal (Λ (Fin.castAdd n i))) 0 * toReal (L i).1 +
        min (toReal (Λ (Fin.castAdd n i))) 0 * toReal (U i).1) * x (Fin.castAdd n i) +
      (max (toReal (Λ (Fin.castAdd n i))) 0 * toReal (L i).2.1 +
        min (toReal (Λ (Fin.castAdd n i))) 0 * toReal (U i).2.1) * x (Fin.natAdd n i) +
      (max (toReal (Λ (Fin.castAdd n i))) 0 * toReal (L i).2.2 +
        min (toReal (Λ (Fin.castAdd n i))) 0 * toReal (U i).2.2)) ≤
      ∑ i : Fin n, toReal (Λ (Fin.castAdd n i)) *
        (x (Fin.castAdd n i) * x (Fin.natAdd n i)) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h := max_add_min (toReal (Λ (Fin.castAdd n i))) 0
    have e1 := mul_le_mul_of_nonneg_left (hL i) (le_max_right (toReal (Λ (Fin.castAdd n i))) 0)
    have e2 := mul_le_mul_of_nonpos_left (hU i) (min_le_right (toReal (Λ (Fin.castAdd n i))) 0)
    -- one of the two parts is zero
    calc _ = max (toReal (Λ (Fin.castAdd n i))) 0 * (toReal (L i).1 * x (Fin.castAdd n i) +
            toReal (L i).2.1 * x (Fin.natAdd n i) + toReal (L i).2.2) +
          min (toReal (Λ (Fin.castAdd n i))) 0 * (toReal (U i).1 * x (Fin.castAdd n i) +
            toReal (U i).2.1 * x (Fin.natAdd n i) + toReal (U i).2.2) := by ring
      _ ≤ _ := add_le_add e1 e2
      _ = _ := by rw [← add_mul, h, add_zero]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hp
  linarith

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
