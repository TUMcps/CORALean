module

public import CORALean.ContSet.HPolytope.Float.Operations.ContainsPoint
public import CORALean.ContSet.HPolytope.Float.Theorems.MemNominalIff

@[expose] public section

/-!
# `HPolytope.containsPoint` is right in both answers

Every row is decided in exact arithmetic. If all hold and the error box holds the origin, the point
is a nominal one; if one fails and the error box is the origin alone, the polytope is its nominal
part and the point is not in it.

## Inputs
* `P` – H-polytope
* `x` – point of length `n`

## Hypotheses
* none

## Conclusion
* an answer is `true` exactly if `P` holds the point
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Pointwise Matrix FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem HPolytope.containsPoint_sound {P : HPolytope 𝕋 (Vec 𝕋 n)} {x : Vec 𝕋 n} : -- --- CONCL ---
    ∀ r ∈ P.containsPoint x, r = true ↔ toRealVec x ∈ P.toSet := by -- --- PROOF ---
  intro r h
  rw [Option.mem_def] at h
  -- the rows, decided over ℚ, are those of the nominal part
  have hrows : ((List.finRange P.m).all (fun i => decide (∑ j, ToRat.toRat (P.A i j)
        * ToRat.toRat (x j) ≤ ToRat.toRat (P.b i) + |ToRat.toRat (P.b_error i)|)) = true
      ∧ (List.finRange P.me).all (fun i => decide (|∑ j, ToRat.toRat (P.Ae i j)
        * ToRat.toRat (x j) - ToRat.toRat (P.be i)| ≤ |ToRat.toRat (P.be_error i)|)) = true)
      ↔ toRealVec x ∈ P.nominal.toSet := by
    rw [HPolytope.mem_nominal_iff]
    simp only [List.all_eq_true, List.mem_finRange, forall_const, decide_eq_true_eq, mulVec,
      dotProduct, toRealMat, toRealVec, ← ToRat.toReal_toRat]
    norm_cast
  unfold HPolytope.containsPoint at h
  dsimp only at h
  split at h
  · -- every row holds, and the error is `0`
    rename_i hall
    simp only [Bool.and_eq_true] at hall
    obtain rfl : true = r := Option.some.inj h
    refine iff_of_true rfl (Set.mem_add.mpr ⟨_, hrows.1 hall.1, 0, fun j => ?_, add_zero _⟩)
    have hj := of_decide_eq_true (List.all_eq_true.mp hall.2 j (List.mem_finRange j))
    constructor
    · show toReal (P.I_error.inf j) ≤ 0
      rw [← ToRat.toReal_toRat]
      exact_mod_cast hj.1
    · show (0 : ℝ) ≤ toReal (P.I_error.sup j)
      rw [← ToRat.toReal_toRat]
      exact_mod_cast hj.2
  · rename_i hall
    split at h
    · -- a row fails, and there is no error to repair it
      rename_i hzero
      obtain rfl : false = r := Option.some.inj h
      refine iff_of_false Bool.false_ne_true fun hx => hall ?_
      have hz : ∀ j, toReal (P.I_error.inf j) = 0 ∧ toReal (P.I_error.sup j) = 0 := fun j => by
        have hj := of_decide_eq_true (List.all_eq_true.mp hzero j (List.mem_finRange j))
        rw [← ToRat.toReal_toRat, ← ToRat.toReal_toRat]
        exact_mod_cast hj
      obtain ⟨p, hp, e, he, hpe⟩ := Set.mem_add.mp hx
      have he0 : e = 0 := funext fun j =>
        le_antisymm ((he j).2.trans (hz j).2.le) ((hz j).1.ge.trans (he j).1)
      rw [he0, add_zero] at hpe
      have hr := hrows.2 (hpe ▸ hp)
      simp only [Bool.and_eq_true]
      refine ⟨hr, List.all_eq_true.mpr fun j _ => decide_eq_true ?_⟩
      have hj := of_decide_eq_true (List.all_eq_true.mp hzero j (List.mem_finRange j))
      exact ⟨hj.1.le, hj.2.ge⟩
    · exact absurd h (by simp)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
