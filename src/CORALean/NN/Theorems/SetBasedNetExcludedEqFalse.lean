module

public import CORALean.NN.Operations.SetBasedNetExcluded
public import CORALean.Global.Float.SoundFloatArithmetic

@[expose] public section

/-!
# Lower bounds within the margin keep a polytope open

The other direction of [1, Eq. 8]: what a check may exclude. Where a point of the set meets every
row of a polytope of the set's case, sound lower bounds of the rows are at most the margin, and the
polytope is not excluded.

## Inputs
* `margin` – what a row's lower bound must exceed
* `pc` – the case of each polytope
* `lower` – the lower bounds
* `c` – the set's case
* `p` – a polytope

## Hypotheses
* `hpc` – `p` is of case `c`
* `h` – no lower bound of a row of `p` is above the margin

## Conclusion
* `p` is not excluded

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

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {P K : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem SetBasedNet.excluded_eq_false (margin : 𝕋) (pc : Fin P → ℕ) (lower : Array 𝕋) {c : ℕ}
    {p : Fin P} (hpc : pc p = c)
    (h : ∀ i : Fin K,
      toReal (lower.getD (p.val * K + i.val) zero) ≤ toReal margin) : -- --- CONCL ---
    (SetBasedNet.excluded K margin pc lower c).getD p.val true = false := by -- --- PROOF ---
  unfold SetBasedNet.excluded
  have hp : (List.finRange P)[p.val]? = some p := by
    rw [List.getElem?_eq_getElem (by simp), List.getElem_finRange]
    rfl
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, hp]
  simp only [Option.map_some, Option.getD_some, hpc, bne_self_eq_false, Bool.or_false,
    List.any_eq_false, List.mem_finRange, true_implies, Bool.not_eq_true]
  intro i
  cases hi : ltStrict margin (lower.getD (p.val * K + i.val) zero)
  · rfl
  · linarith [toReal_lt_of_ltStrict hi, h i]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
