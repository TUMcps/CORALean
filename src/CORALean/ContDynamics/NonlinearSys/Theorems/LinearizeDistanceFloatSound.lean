module

public import CORALean.ContDynamics.NonlinearSys.Operations.LinearizeDistanceFloat
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynModelFloatDerivMem

@[expose] public section

/-!
# The distance of a computed linearization bounds the true one

Every entry of `(f₀, A, B)` lies within `NonlinearSys.linearizeDistanceFloat` of the value of the
trees and of their derivative trees at the point.

## Inputs
* `p` – the tuning of the elementary functions
* `f` – the tree of each component
* `x` – the point of the states
* `u` – the point of the inputs
* `f₀` – the computed value
* `A` – the computed state Jacobian
* `B` – the computed input Jacobian
* `d` – the distance

## Hypotheses
* `hd` – the distance exists

## Conclusion
* the value and both Jacobians are within `d` of the exact ones
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float SoundFloatArithmetic FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

omit [ToRat 𝕋] in
/-- A number of the enclosure is within the farthest distance of the computed one. -/
private theorem aux_farthest {a lo hi : 𝕋} {y : ℝ} (h1 : toReal lo ≤ y) (h2 : y ≤ toReal hi) :
    |toReal a - y| ≤ toReal (NonlinearSys.step_farthestFloat a lo hi) := by
  rw [NonlinearSys.step_farthestFloat, toReal_maximum, abs_le']
  refine ⟨le_trans ?_ (le_max_left _ _), le_trans ?_ (le_max_right _ _)⟩
  · exact le_trans (by linarith) (sub_le_subUp a lo)
  · exact le_trans (by linarith) (sub_le_subUp hi a)


-- =======================================  MAIN THEOREM  ======================================= --

/-- A computed linearization lies within the stated distance of the exact one. -/
theorem NonlinearSys.linearizeDistanceFloat_sound (p : ℕ) (f : Fin n → DynExpr 𝕋) (x : Vec 𝕋 n)
    (u : Vec 𝕋 m) (f₀ : Vec 𝕋 n) (A : Mat 𝕋 n n) (B : Mat 𝕋 n m) {d : 𝕋}
    (hd : d ∈ NonlinearSys.linearizeDistanceFloat p f x u f₀ A B) : -- --- CONCL ---
    (∀ i, |toReal (f₀ i) - (f i).eval (toRealVec x) (toRealVec u)| ≤ toReal d)
    ∧ (∀ i j, |toReal (A i j) - ((f i).diff n j).eval (toRealVec x) (toRealVec u)| ≤ toReal d)
    ∧ ∀ i (j : Fin m),
      |toReal (B i j) - ((f i).diff n (n + j)).eval (toRealVec x) (toRealVec u)|
        ≤ toReal d := by -- --- PROOF ---
  -- the guard: the trees are smooth at the point
  unfold NonlinearSys.linearizeDistanceFloat at hd
  dsimp only at hd
  split at hd
  · simp at hd
  rename_i hD
  rw [Bool.not_eq_true, Bool.not_eq_false'] at hD
  obtain rfl := Option.some.inj (Option.mem_def.mp hd)
  -- the value and the Jacobians lie in the enclosures at the point boxes
  obtain ⟨hF, hJx, hJu, _⟩ := NonlinearSys.dynModelFloat_deriv_mem (xs := fun _ => toRealVec x)
    (us := fun _ => toRealVec u) hD (fun _ => Interval.mem_point (α := Vec 𝕋 n) x)
    fun _ => Interval.mem_point (α := Vec 𝕋 m) u
  -- so each entry is below its row's largest distance, which is below the largest one
  refine ⟨fun i => ?_, fun i j => ?_, fun i j => ?_⟩
  all_goals
    refine le_trans ?_ (le_maximumOver _ i)
    rw [toReal_maximum]
  · exact le_trans (aux_farthest (hF i).1 (hF i).2) (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    rw [toReal_maximum]
    refine le_trans (aux_farthest (hJx (i, j)).1 (hJx (i, j)).2) (le_trans ?_ (le_max_left _ _))
    exact le_maximumOver (fun j => NonlinearSys.step_farthestFloat (A i j)
      (((NonlinearSys.dynModelFloat p n m f).jacX (Interval.point x) (Interval.point u)).inf i j)
      (((NonlinearSys.dynModelFloat p n m f).jacX (Interval.point x) (Interval.point u)).sup i j)) j
  · refine le_trans ?_ (le_max_right _ _)
    rw [toReal_maximum]
    refine le_trans (aux_farthest (hJu (i, j)).1 (hJu (i, j)).2) (le_trans ?_ (le_max_right _ _))
    exact le_maximumOver (fun j => NonlinearSys.step_farthestFloat (B i j)
      (((NonlinearSys.dynModelFloat p n m f).jacU (Interval.point x) (Interval.point u)).inf i j)
      (((NonlinearSys.dynModelFloat p n m f).jacU (Interval.point x) (Interval.point u)).sup i j)) j

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
