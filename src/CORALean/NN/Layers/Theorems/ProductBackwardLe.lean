module

public import CORALean.Global.Float.SoundFloatArithmetic
public import CORALean.NN.Layers.Operations.ProductBackward
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# CROWN's step through a product layer is a lower bound

For operands in their box, the row on the operands with its constant is at most the row on the
products with the constant before, for either sign of the entries. `productLine_encloses` gives the
offsets that the theorem asks for.

## Inputs
* `m` – slopes `[m_a; m_b]` of the line
* `bl` – lower offsets
* `bu` – upper offsets
* `l` – lower ends of the operands
* `u` – upper ends of the operands
* `Λ` – row on the outputs
* `c` – constant of the row
* `x` – the operands

## Hypotheses
* `hx` – the operands lie in their box
* `hline` – the line misses every product by its offsets at most
* `hzero` – the offsets of the zero half enclose zero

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


-- =======================================  MAIN THEOREM  ======================================= --

theorem productBackward_le (m bl bu l u Λ : Vec 𝕋 (n + n)) (c : 𝕋) {x : Vec ℝ (n + n)}
    (hx : ∀ k, toReal (l k) ≤ x k ∧ x k ≤ toReal (u k))
    (hline : ∀ i : Fin n, let r := x (Fin.castAdd n i) * x (Fin.natAdd n i) -
        (toReal (m (Fin.castAdd n i)) * x (Fin.castAdd n i) +
          toReal (m (Fin.natAdd n i)) * x (Fin.natAdd n i))
      toReal (bl (Fin.castAdd n i)) ≤ r ∧ r ≤ toReal (bu (Fin.castAdd n i)))
    (hzero : ∀ i : Fin n, toReal (bl (Fin.natAdd n i)) ≤ 0 ∧ 0 ≤ toReal (bu
    (Fin.natAdd n i))) : -- --- CONCL ---
    ∑ k, toReal ((productBackward m bl bu l u Λ c).1 k) * x k +
        toReal (productBackward m bl bu l u Λ c).2 ≤
      toReal c + ∑ i : Fin n, toReal (Λ (Fin.castAdd n i)) *
        (x (Fin.castAdd n i) * x (Fin.natAdd n i)) := by -- --- PROOF ---
  have get : ∀ {N : ℕ} (f : Fin N → 𝕋) (k : Fin N), (Vector.ofFn f).get k = f k := fun f k => by
    rw [Vector.get]; simp
  simp only [productBackward, get]
  set p : Vec 𝕋 (n + n) := fun i => maximum (Λ i) zero
  set q : Vec 𝕋 (n + n) := fun i => minimum (Λ i) zero
  set g : Vec 𝕋 (n + n) :=
    Fin.addCases (fun i => Λ (Fin.castAdd n i)) fun i => Λ (Fin.castAdd n i) with hg
  -- the row at `x`, up to its gap at the largest operand
  have hrow : ∀ k, toReal (mulDown (m k) (g k)) * x k ≤ toReal (m k) * toReal (g k) * x k +
      toReal (subUp (mulUp (m k) (g k)) (mulDown (m k) (g k))) *
        toReal (maximum (absolute (l k)) (absolute (u k))) := by
    intro k
    have h1 := mulDown_le_mul (m k) (g k)
    have h2 := mul_le_mulUp (m k) (g k)
    have h3 := sub_le_subUp (mulUp (m k) (g k)) (mulDown (m k) (g k))
    have h4 : |x k| ≤ toReal (maximum (absolute (l k)) (absolute (u k))) := by
      rw [toReal_maximum, toReal_absolute, toReal_absolute]
      exact abs_le_max_abs_abs (hx k).1 (hx k).2
    have h5 : |(toReal (m k) * toReal (g k) - toReal (mulDown (m k) (g k))) * x k| ≤
        toReal (subUp (mulUp (m k) (g k)) (mulDown (m k) (g k))) *
          toReal (maximum (absolute (l k)) (absolute (u k))) := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr h1)]
      exact mul_le_mul (by linarith) h4 (abs_nonneg _) (by linarith)
    linarith [(abs_le.mp h5).1]
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hrow k
  rw [Finset.sum_add_distrib] at hsum
  have hgap := le_dotUp (fun k => subUp (mulUp (m k) (g k)) (mulDown (m k) (g k)))
    fun k => maximum (absolute (l k)) (absolute (u k))
  -- the constant
  have h1 := subDown_le_sub (addDown (addDown c (dotDown p bl)) (dotDown q bu))
    (dotUp (fun k => subUp (mulUp (m k) (g k)) (mulDown (m k) (g k)))
      fun k => maximum (absolute (l k)) (absolute (u k)))
  have h2 := addDown_le_add (addDown c (dotDown p bl)) (dotDown q bu)
  have h3 := addDown_le_add c (dotDown p bl)
  have h4 := dotDown_le p bl
  have h5 := dotDown_le q bu
  -- the offsets, pair by pair, and the second half against zero
  have hoff : ∑ k, toReal (p k) * toReal (bl k) + ∑ k, toReal (q k) * toReal (bu k) ≤
      ∑ i : Fin n, toReal (Λ (Fin.castAdd n i)) * (x (Fin.castAdd n i) * x (Fin.natAdd n i)) -
        ∑ k, toReal (m k) * toReal (g k) * x k := by
    rw [Fin.sum_univ_add, Fin.sum_univ_add (f := fun k => toReal (q k) * toReal (bu k)),
      Fin.sum_univ_add (f := fun k => toReal (m k) * toReal (g k) * x k)]
    simp only [hg, Fin.addCases_left, Fin.addCases_right]
    have hA : ∑ i : Fin n, toReal (p (Fin.castAdd n i)) * toReal (bl (Fin.castAdd n i)) +
        ∑ i : Fin n, toReal (q (Fin.castAdd n i)) * toReal (bu (Fin.castAdd n i)) ≤
          ∑ i : Fin n, (toReal (Λ (Fin.castAdd n i)) *
            (x (Fin.castAdd n i) * x (Fin.natAdd n i)) -
              toReal (m (Fin.castAdd n i)) * toReal (Λ (Fin.castAdd n i)) * x (Fin.castAdd n i) -
              toReal (m (Fin.natAdd n i)) * toReal (Λ (Fin.castAdd n i)) * x (Fin.natAdd n i)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      -- a row above zero takes the lower offset, one below the upper
      obtain ⟨g1, g2⟩ := hline i
      simp only [p, q, toReal_maximum, toReal_minimum, toReal_zero]
      rcases le_total 0 (toReal (Λ (Fin.castAdd n i))) with h | h
      · rw [max_eq_left h, min_eq_right h]
        nlinarith [mul_le_mul_of_nonneg_left g1 h]
      · rw [max_eq_right h, min_eq_left h]
        nlinarith [mul_le_mul_of_nonpos_left g2 h]
    have hB : ∑ i : Fin n, toReal (p (Fin.natAdd n i)) * toReal (bl (Fin.natAdd n i)) ≤ 0 :=
      Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos
        (by simp only [p, toReal_maximum, toReal_zero]; exact le_max_right _ _) (hzero i).1
    have hC : ∑ i : Fin n, toReal (q (Fin.natAdd n i)) * toReal (bu (Fin.natAdd n i)) ≤ 0 :=
      Finset.sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg
        (by simp only [q, toReal_minimum, toReal_zero]; exact min_le_right _ _) (hzero i).2
    simp only [Finset.sum_sub_distrib] at hA
    linarith
  linarith

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
