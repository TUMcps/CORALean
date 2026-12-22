module

public import CORALean.ContDynamics.NonlinearSys.Definitions.FloatModel

@[expose] public section

/-!
# A model that encloses on every box needs no Lipschitz bound of its own

Where the field and slope boxes enclose on every box, whatever `FloatModel.dom` accepts, the last
clause of `Encloses`, that the field is Lipschitz in the state a little beyond a box, follows from
the slopes: the box widened by `1` is a box too, and the entries of its slope matrices are bounded
by the ends of the Jacobian box. So a model of total functions is proved to enclose its system from
the value and the slope alone.

## Inputs
* `fm` – float model
* `sys` – system

## Hypotheses
* `hf` – the field box holds the field, on every box
* `hs` – the Jacobian boxes hold a slope between any two points, on every box

## Conclusion
* the model encloses the system
-/

-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic Matrix

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The matrices of a box have one Lipschitz constant. -/
private theorem aux_lipschitz (M : Interval (Mat 𝕋 n n)) : -- --- CONCL ---
    ∃ L ≥ (0 : ℝ), ∀ J ∈ M.toSet, ∀ v : Vec ℝ n, ‖J *ᵥ v‖ ≤ L * ‖v‖ := by -- --- PROOF ---
  set S : ℝ := ∑ i, ∑ k, (|toReal (M.inf i k)| + |toReal (M.sup i k)|)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => by positivity
  refine ⟨n * S, by positivity, fun J hJ v => ?_⟩
  -- every entry of `J` is at most `S`
  have hent : ∀ i k, |J i k| ≤ S := by
    intro i k
    obtain ⟨h1, h2⟩ := Interval.mem_mat_iff.mp hJ i k
    have hle : |J i k| ≤ |toReal (M.inf i k)| + |toReal (M.sup i k)| := by
      rw [abs_le]
      constructor
      · linarith [neg_abs_le (toReal (M.inf i k)), abs_nonneg (toReal (M.sup i k))]
      · linarith [le_abs_self (toReal (M.sup i k)), abs_nonneg (toReal (M.inf i k))]
    -- and a single term is at most the double sum
    refine hle.trans ?_
    calc |toReal (M.inf i k)| + |toReal (M.sup i k)|
        ≤ ∑ k', (|toReal (M.inf i k')| + |toReal (M.sup i k')|) :=
          Finset.single_le_sum (f := fun k' => |toReal (M.inf i k')| + |toReal (M.sup i k')|)
            (fun k' _ => by positivity) (Finset.mem_univ k)
      _ ≤ S := Finset.single_le_sum (f := fun i' => ∑ k', (|toReal (M.inf i' k')| +
            |toReal (M.sup i' k')|)) (fun i' _ => Finset.sum_nonneg fun k' _ => by positivity)
            (Finset.mem_univ i)
  -- each row of `J v` is at most `n S ‖v‖`
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [Real.norm_eq_abs]
  calc |(J *ᵥ v) i| = |∑ k, J i k * v k| := rfl
    _ ≤ ∑ k, |J i k * v k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin n, S * ‖v‖ := Finset.sum_le_sum fun k _ => by
        rw [abs_mul]
        exact mul_le_mul (hent i k) (by simpa using norm_le_pi_norm v k) (abs_nonneg _) hS0
    _ = n * S * ‖v‖ := by simp [mul_assoc]

/-- A point within `1` of a box is in the box widened by `1` on every side. -/
private theorem aux_widen {X : Interval (Vec 𝕋 n)} {z y : Vec ℝ n} (hy : y ∈ X.toSet)
    (hz : dist z y < 1) : -- --- CONCL ---
    z ∈ (⟨fun i => subDown (X.inf i) one, fun i => addUp (X.sup i) one⟩ :
      Interval (Vec 𝕋 n)).toSet := by -- --- PROOF ---
  intro i
  have hd : |z i - y i| < 1 := by
    have := dist_le_pi_dist z y i
    rw [Real.dist_eq] at this
    exact lt_of_le_of_lt this hz
  obtain ⟨hd1, hd2⟩ := abs_lt.mp hd
  have r1 := subDown_le_sub (X.inf i) one
  have r2 := add_le_addUp (X.sup i) one
  rw [toReal_one] at r1 r2
  have hy1 : toReal (X.inf i) ≤ y i := (hy i).1
  have hy2 : y i ≤ toReal (X.sup i) := (hy i).2
  exact ⟨by show toReal (subDown (X.inf i) one) ≤ z i; linarith,
    by show z i ≤ toReal (addUp (X.sup i) one); linarith⟩


-- =======================================  MAIN THEOREM  ======================================= --

theorem NonlinearSys.FloatModel.Encloses.of_forall {fm : NonlinearSys.FloatModel 𝕋 n m}
    {sys : NonlinearSys n m}
    (hf : ∀ (X : Interval (Vec 𝕋 n)) (U : Interval (Vec 𝕋 m)),
      ∀ x ∈ X.toSet, ∀ u ∈ U.toSet, sys.f x u ∈ (fm.f X U).toSet)
    (hs : ∀ (X : Interval (Vec 𝕋 n)) (U : Interval (Vec 𝕋 m)),
      ∀ x ∈ X.toSet, ∀ x' ∈ X.toSet, ∀ u ∈ U.toSet, ∀ u' ∈ U.toSet,
        ∃ Jx ∈ (fm.jacX X U).toSet, ∃ Ju ∈ (fm.jacU X U).toSet,
          sys.f x u - sys.f x' u' = Jx *ᵥ (x - x') + Ju *ᵥ (u - u')) : -- --- CONCL ---
    fm.Encloses sys := by -- --- PROOF ---
  refine ⟨fun X U _ => hf X U, fun X U _ => hs X U, fun X U _ => ⟨1, one_pos, ?_⟩⟩
  -- the box widened by `1` on every side holds the neighborhood
  obtain ⟨L, hL0, hL⟩ := aux_lipschitz (M := fm.jacX
    ⟨fun i => subDown (X.inf i) one, fun i => addUp (X.sup i) one⟩ U)
  refine ⟨L, hL0, fun x hx x' hx' u hu => ?_⟩
  obtain ⟨y, hy, hxy⟩ := Metric.mem_thickening_iff.mp hx
  obtain ⟨y', hy', hxy'⟩ := Metric.mem_thickening_iff.mp hx'
  obtain ⟨Jx, hJx, Ju, -, hslope⟩ := hs _ U x (aux_widen hy hxy) x' (aux_widen hy' hxy') u hu u hu
  rw [hslope, sub_self, Matrix.mulVec_zero, add_zero]
  exact hL Jx hJx _

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
