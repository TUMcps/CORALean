module

public import CORALean.ContDynamics.LinearSys.Operations.Basic
public import CORALean.Global.Float.Instances.Real.Instances

@[expose] public section

/-!
# Over ℝ the dot product of the search is the sum of the products

## Inputs
* `a` – real normal
* `x` – real point

## Hypotheses
* none

## Conclusion
* the dot product summed from the left is the finite sum `Σᵢ aᵢ xᵢ`
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {q : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearSys.verifyDotFloat_real (a x : Vec ℝ q) : -- --- CONCL ---
    LinearSys.verifyDotFloat a x = ∑ i, a i * x i := by -- --- PROOF ---
  have h : ∀ (l : List (Fin q)) (s : ℝ), l.foldl (fun s i => addUp s (mulUp (a i) (x i))) s =
      s + (l.map fun i => a i * x i).sum := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      intro s
      rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, ← add_assoc]
      rfl
  rw [Fin.sum_univ_def]
  exact (h _ 0).trans (zero_add _)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
