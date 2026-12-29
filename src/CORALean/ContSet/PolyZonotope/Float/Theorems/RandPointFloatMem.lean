module

public import CORALean.ContSet.PolyZonotope.Float.Operations.RandPointFloat
public import CORALean.ContSet.PolyZonotope.Real.PolyZonotope
public import CORALean.Global.Float.SumUpReal
public import Mathlib.Algebra.BigOperators.Pi

@[expose] public section

/-!
# A random point lies in its polynomial zonotope

At `ℝ` the point of `PolyZonotope.randPointFloat` at factors in `[-1, 1]` lies in the set.

## Inputs
* `n` – dimension
* `p` – number of dependent factors
* `h` – number of dependent generators
* `q` – number of independent generators
* `c` – center
* `G` – dependent generators
* `E` – exponents
* `GI` – independent generators
* `a` – dependent factors
* `b` – independent factors

## Hypotheses
* `a_le` – every dependent factor lies in `[-1, 1]`
* `b_le` – every independent factor lies in `[-1, 1]`

## Conclusion
* the point lies in the polynomial zonotope
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A left fold of products is the product. -/
private theorem PolyZonotope.aux_foldl {ι : Type} (f : ι → ℝ) :
    ∀ (l : List ι) (s : ℝ), l.foldl (fun acc k => acc * f k) s = s * (l.map f).prod := by
  intro l
  induction l with
  | nil => intro s; simp
  | cons k l ih => intro s; simp [ih, mul_assoc]


-- =======================================  MAIN THEOREM  ======================================= --

theorem PolyZonotope.randPointFloat_mem {n p h q : ℕ} (c : Vec ℝ n) (G : Mat ℝ n h)
    (E : Fin p → Fin h → ℕ) (GI : Mat ℝ n q) (a : Vec ℝ p) (b : Vec ℝ q)
    (a_le : ∀ k, |a k| ≤ 1) (b_le : ∀ j, |b j| ≤ 1) : -- --- CONCL ---
    PolyZonotope.randPointFloat c G E GI a b ∈
      (⟨p, h, q, c, fun j i => G i j, E, fun j i => GI i j⟩ :
        Real.PolyZonotope (Fin n → ℝ)).toSet := by -- --- PROOF ---
  -- the repeated products are the monomials
  have mono : ∀ j : Fin h, (List.finRange p).foldl
      (fun acc k => acc * (List.range (E k j)).foldl (fun x _ => x * a k) 1) 1 =
      Real.PolyZonotope.monomial E a j := by
    intro j
    have pow : ∀ k, (List.range (E k j)).foldl (fun x _ => x * a k) 1 = a k ^ E k j := by
      intro k
      rw [PolyZonotope.aux_foldl (fun _ => a k), one_mul, List.map_const', List.prod_replicate,
        List.length_range]
    simp only [pow]
    rw [PolyZonotope.aux_foldl (fun k => a k ^ E k j), one_mul, Real.PolyZonotope.monomial,
      Fin.prod_univ_def]
  -- the factors are the coefficients, entry by entry
  refine ⟨a, b, a_le, b_le, funext fun i => ?_⟩
  change c i + dotUp (G i) (fun j => (List.finRange p).foldl
      (fun acc k => acc * (List.range (E k j)).foldl (fun x _ => x * a k) 1) 1) +
      dotUp (GI i) b =
    (c + ∑ j, Real.PolyZonotope.monomial E a j • (fun i => G i j) +
      ∑ j, b j • fun i => GI i j) i
  unfold dotUp
  rw [sumUp_real, sumUp_real, Pi.add_apply, Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
  congr 1
  · refine congrArg (c i + ·) (Finset.sum_congr rfl fun j _ => ?_)
    change G i j * _ = _ * G i j
    beta_reduce
    rw [mono, mul_comm]
  · exact Finset.sum_congr rfl fun j _ => mul_comm (GI i j) (b j)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
