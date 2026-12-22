module

public import CORALean.NN.Operations.SetBasedNetRowLowerBounds
public import CORALean.NN.Theorems.SetBasedNetErrorBoundLe
public import CORALean.ContSet.Zonotope.Float.Definitions.ContainsAt

@[expose] public section

/-!
# The lower bounds of the rows hold on the zonotope

At a sound dtype: the center's part rounded down, each generator's by its larger rounded absolute
value, the error box by its radii ([1, Eq. 8]).

## Inputs
* `A` – rows of the polytopes
* `b` – offsets of the rows
* `Y` – the zonotope
* `p` – a polytope
* `r` – one of its rows
* `γ` – weights of a point
* `y` – the point

## Hypotheses
* `hY` – `y` is `Y`'s point at `γ`

## Conclusion
* the lower bound of the row is at most the row at `y`

## References

* [1] [L. Koller, T. Ladner and M. Althoff. "Out of the Shadows: Exploring a Latent Space for Neural
      Network Verification". Proceedings of the International Conference on Learning
      Representations, 2026.](../../../../references/2026/koller-iclr-latent-space.md)
-/

-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {k P K : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- Entry `i K + r` of lists of length `K` joined is entry `r` of list `i`. -/
private theorem SetBasedNet.aux_flatMap {α β : Type} (G : β → List α) (hG : ∀ x, (G x).length = K)
    (l : List β) (i r : ℕ) (hr : r < K) : -- --- CONCL ---
    (l.flatMap G)[i * K + r]? = l[i]?.bind fun x => (G x)[r]? := by -- --- PROOF ---
  induction l generalizing i with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      rw [zero_mul, zero_add, List.getElem?_append_left (by rw [hG]; exact hr)]
      simp
    | succ i =>
      have e : (i + 1) * K + r = (G x).length + (i * K + r) := by rw [hG]; ring
      rw [e, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, ih]
      simp


-- =======================================  MAIN THEOREM  ======================================= --

theorem SetBasedNet.rowLowerBounds_le (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K)
    (Y : Zonotope (Vec 𝕋 k)) (p : Fin P) (r : Fin K) {γ : Fin Y.h → ℝ} {y : Vec ℝ k}
    (hY : Y.ContainsAt γ y) : -- --- CONCL ---
    toReal ((SetBasedNet.rowLowerBounds A b Y).getD (p.val * K + r.val) zero) ≤
      ∑ j, toReal (A p r j) * y j - toReal (b p r) := by -- --- PROOF ---
  -- the entry of row `r` of polytope `p`
  unfold SetBasedNet.rowLowerBounds
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    SetBasedNet.aux_flatMap _ (fun _ => by simp) _ _ _ r.isLt]
  have hp : (List.finRange P)[p.val]? = some p := by
    rw [List.getElem?_eq_getElem (by simp), List.getElem_finRange]
    rfl
  have hr : (List.finRange K)[r.val]? = some r := by
    rw [List.getElem?_eq_getElem (by simp), List.getElem_finRange]
    rfl
  simp only [hp, hr, List.getElem?_map, Option.bind_some, Option.map_some, Option.getD_some]
  obtain ⟨hγ, e, he, hy⟩ := hY
  set gens := sumUp fun g : Fin Y.h => maximum (absolute (dotUp (Y.G g) (A p r)))
    (absolute (dotDown (Y.G g) (A p r)))
  -- the row at `y`: the center's, the generators' and the error's parts
  have hsplit : ∑ j, toReal (A p r j) * y j = ∑ j, toReal (Y.c j) * toReal (A p r j) +
      ∑ g, (∑ j, toReal (Y.G g j) * toReal (A p r j)) * γ g + ∑ j, toReal (A p r j) * e j := by
    simp only [hy, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm (f := fun j g => toReal (A p r j) * (toReal (Y.G g j) * γ g))]
    congr 1
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun j _ => ?_
      ring
  have hc := dotDown_le Y.c (A p r)
  have hE := abs_le.mp (SetBasedNet.errorBound_le Y.I_error (A p r) he)
  -- each generator's part at least minus its larger rounded absolute value
  have hg : -toReal gens ≤ ∑ g, (∑ j, toReal (Y.G g j) * toReal (A p r j)) * γ g := by
    refine le_trans (neg_le_neg (sum_le_sumUp _)) ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun g _ => ?_
    have hu := le_dotUp (Y.G g) (A p r)
    have hd := dotDown_le (Y.G g) (A p r)
    have hγg := abs_le.mp (hγ g)
    -- the exact weight lies between its two roundings
    rw [toReal_maximum, toReal_absolute, toReal_absolute]
    have hm : |∑ j, toReal (Y.G g j) * toReal (A p r j)| ≤
        max |toReal (dotUp (Y.G g) (A p r))| |toReal (dotDown (Y.G g) (A p r))| := by
      rw [abs_le]
      constructor
      · linarith [le_max_right |toReal (dotUp (Y.G g) (A p r))| |toReal (dotDown (Y.G g) (A p r))|,
          neg_abs_le (toReal (dotDown (Y.G g) (A p r)))]
      · linarith [le_max_left |toReal (dotUp (Y.G g) (A p r))| |toReal (dotDown (Y.G g) (A p r))|,
          le_abs_self (toReal (dotUp (Y.G g) (A p r)))]
    have := abs_le.mp hm
    have h1 : -|∑ j, toReal (Y.G g j) * toReal (A p r j)| ≤
        (∑ j, toReal (Y.G g j) * toReal (A p r j)) * γ g := by
      have : |(∑ j, toReal (Y.G g j) * toReal (A p r j)) * γ g| ≤
          |∑ j, toReal (Y.G g j) * toReal (A p r j)| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hγ g)
      linarith [neg_abs_le ((∑ j, toReal (Y.G g j) * toReal (A p r j)) * γ g)]
    linarith
  -- the three subtractions rounded down
  have h1 := subDown_le_sub (dotDown Y.c (A p r)) gens
  have h2 := subDown_le_sub (subDown (dotDown Y.c (A p r)) gens) (b p r)
  have h3 := subDown_le_sub (subDown (subDown (dotDown Y.c (A p r)) gens) (b p r))
    (SetBasedNet.errorBound Y.I_error (A p r))
  rw [hsplit]
  linarith [hE.1]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
