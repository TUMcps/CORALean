module

public import CORALean.NN.Operations.SetBasedNetBetterRows

@[expose] public section

/-!
# The better of two lower bounds of a row is a lower bound

`SetBasedNet.betterRows` keeps a row's bound below its value where the bound so far is below it and
the new bound of `A y` is.

## Inputs
* `b` – the offsets
* `rows` – the polytopes to bound
* `bound` – a bound of `A y` per row
* `lower` – the bounds so far
* `p` – a polytope
* `i` – a row
* `s` – the value of `A y` on the row

## Hypotheses
* `hl` – the bound so far is below `s - b`
* `hb` – a bounded polytope's `bound` is below `s`

## Conclusion
* the entry of `p` and `i` is below `s - b`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {P K : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

omit [SoundFloatArithmetic 𝕋] in
/-- Entry `p K + i` of the entries of the pairs `(p, i)` in order. -/
private theorem SetBasedNet.aux_pairs (G : Fin P → Fin K → 𝕋) (p : Fin P)
    (i : Fin K) : -- --- CONCL ---
    (((List.finRange P).flatMap fun p => (List.finRange K).map (G p)).toArray).getD
      (p.val * K + i.val) zero = G p i := by -- --- PROOF ---
  -- entry `j K + i` of the pairs of any polytopes `l`
  have key : ∀ (l : List (Fin P)) (j : ℕ), (l.flatMap fun p => (List.finRange K).map
      (G p))[j * K + i.val]? = l[j]?.map fun p => G p i := by
    intro l
    induction l with
    | nil => simp
    | cons q l ih =>
      intro j
      rw [List.flatMap_cons]
      cases j with
      | zero =>
        rw [zero_mul, zero_add, List.getElem?_append_left (by simp)]
        simp
      | succ j =>
        -- past the `K` entries of the first polytope
        have e : (j + 1) * K + i.val = ((List.finRange K).map (G q)).length + (j * K + i.val) := by
          simp only [List.length_map, List.length_finRange]
          ring
        rw [e, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, ih]
        simp
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, key]
  simp


-- =======================================  MAIN THEOREM  ======================================= --

theorem SetBasedNet.betterRows_le (b : Fin P → Vec 𝕋 K) (rows : Fin P → Bool)
    (bound : Fin P → Fin K → 𝕋) (lower : Array 𝕋) (p : Fin P) (i : Fin K) {s : ℝ}
    (hl : toReal (lower.getD (p.val * K + i.val) zero) ≤ s - toReal (b p i))
    (hb : rows p = true → toReal (bound p i) ≤ s) : -- --- CONCL ---
    toReal ((SetBasedNet.betterRows b rows bound lower).getD (p.val * K + i.val) zero) ≤
      s - toReal (b p i) := by -- --- PROOF ---
  unfold SetBasedNet.betterRows
  rw [SetBasedNet.aux_pairs]
  split_ifs with h
  · rw [toReal_maximum]
    exact max_le hl (by linarith [subDown_le_sub (bound p i) (b p i), hb h])
  · exact hl

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
