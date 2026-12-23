module

public import CORALean.ContDynamics.NonlinDASys.Definitions.ReducedAt
public import CORALean.ContDynamics.NonlinDASys.Definitions.Stacked
public import CORALean.ContDynamics.NonlinDASys.Operations.AlgModel
public import CORALean.ContDynamics.NonlinearSys.Theorems.AffinePullbackFloatEncloses

@[expose] public section

/-!
# `algModel` encloses the field with the constraint added

`reducedAt` is the stacked field in the coordinates `(x, w)`, its value multiplied by
`[I, -M; 0, -N]`, so `Encloses.affinePullback` applies: row by row, the two matrices stored by
`algModel` are the maps `(x, w) ↦ (x, w - S x)` and `(a, b) ↦ (a - M b, -N b)`.

## Inputs
* `fm` – float model of `(f, g)` over `(x, y)`
* `sys` – differential-algebraic system
* `P` – point and matrices of the linearization

## Hypotheses
* `h` – the model encloses the stacked field

## Conclusion
* the model over `(x, w)` encloses `reducedAt`
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic Matrix

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n p m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A row of the identity and a row `r`, applied to a stacked vector. -/
private theorem aux_row_left {k l : ℕ} (r : Vec 𝕋 l) (v : Vec ℝ k) (w : Vec ℝ l) (i : Fin k) :
    ∑ j, toReal ((Fin.append (fun j => if i = j then one else zero) r : Vec 𝕋 (k + l)) j) *
      Fin.append v w j = v i + ∑ j, toReal (r j) * w j := by
  simp [Fin.sum_univ_add, apply_ite toReal, toReal_one, toReal_zero]

/-- A row `r` and a row of the identity, applied to a stacked vector. -/
private theorem aux_row_right {k l : ℕ} (r : Vec 𝕋 k) (v : Vec ℝ k) (w : Vec ℝ l) (i : Fin l) :
    ∑ j, toReal ((Fin.append r (fun j => if i = j then one else zero) : Vec 𝕋 (k + l)) j) *
      Fin.append v w j = ∑ j, toReal (r j) * v j + w i := by
  simp [Fin.sum_univ_add, apply_ite toReal, toReal_one, toReal_zero]

/-- A negated row, applied. -/
private theorem aux_row_neg {k : ℕ} (r : Vec 𝕋 k) (v : Vec ℝ k) :
    ∑ j, toReal ((-r) j) * v j = -∑ j, toReal (r j) * v j := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  show toReal (neg (r j)) * v j = _
  rw [toReal_neg, neg_mul]


-- =======================================  MAIN THEOREM  ======================================= --

/-- The model over the states `(x, w)` encloses `reducedAt`. -/
theorem NonlinearSys.FloatHessModel.Encloses.algModel
    {fm : NonlinearSys.FloatHessModel 𝕋 (n + p) m} {sys : NonlinDASys n p m}
    (h : fm.Encloses sys.stacked) (P : NonlinDASys.LoopPoint 𝕋 n p) : -- --- CONCL ---
    (NonlinDASys.algModel fm P).Encloses (sys.reducedAt P) := by -- --- PROOF ---
  refine h.affinePullback _ _ _ _ fun v u => ?_
  -- the point `(x, y)` of the old coordinates
  set x : Vec ℝ n := fun i => v (Fin.castAdd p i) with hx
  set w : Vec ℝ p := fun i => v (Fin.natAdd n i) with hw
  have hv : v - toRealVec (Fin.append P.xs fun _ => (zero : 𝕋)) =
      Fin.append (x - toRealVec P.xs) w := by
    funext a
    refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;> simp [toRealVec, toReal_zero, x, w]
  have hz : toRealVec (Fin.append P.xs P.ys) + toRealMat (Fin.append
      (fun i => Fin.append (fun j => if i = j then (one : 𝕋) else zero) fun _ => zero)
      fun i => Fin.append (-P.S i) fun j => if i = j then one else zero) *ᵥ
        (v - toRealVec (Fin.append P.xs fun _ => (zero : 𝕋))) =
      Fin.append x (toRealVec P.ys - toRealMat P.S *ᵥ (x - toRealVec P.xs) + w) := by
    -- row by row: `x`, then `y✱ - S (x - x✱) + w`
    rw [hv]
    funext a
    refine Fin.addCases (fun i => ?_) (fun i => ?_) a
    · have hr := aux_row_left (fun _ => (zero : 𝕋)) (x - toRealVec P.xs) w i
      simp only [toReal_zero, zero_mul, Finset.sum_const_zero, add_zero] at hr
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, toRealMat, Fin.append_left]
      rw [hr]
      simp [toRealVec]
    · have hr := aux_row_right (-(P.S i)) (x - toRealVec P.xs) w i
      rw [aux_row_neg] at hr
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, toRealMat, Fin.append_right]
      refine (congrArg (_ + ·) hr).trans ?_
      simp only [toRealVec, Fin.append_right, Pi.sub_apply, Matrix.mulVec, dotProduct, toRealMat]
      ring
  rw [hz]
  -- the rows of `[I, -M; 0, -N]`, at the values of `f` and `g`
  set y := toRealVec P.ys - toRealMat P.S *ᵥ (x - toRealVec P.xs) + w with hy
  have hs : sys.stacked.f (Fin.append x y) u = Fin.append (sys.f x y u) (sys.g x y u) := by
    simp [NonlinDASys.stacked]
  rw [hs]
  funext a
  refine Fin.addCases (fun i => ?_) (fun i => ?_) a
  · have hr := aux_row_left (-(P.M i)) (sys.f x y u) (sys.g x y u) i
    rw [aux_row_neg] at hr
    simp only [Matrix.mulVec, dotProduct, toRealMat, Fin.append_left]
    refine Eq.trans ?_ hr.symm
    show Fin.append (sys.f x y u - toRealMat P.M *ᵥ sys.g x y u) _ (Fin.castAdd p i) = _
    rw [Fin.append_left]
    simp [sub_eq_add_neg, Matrix.mulVec, dotProduct, toRealMat]
  · have hr := aux_row_neg (P.N i) (sys.g x y u)
    show Fin.append _ (-(toRealMat P.N *ᵥ sys.g x y u)) (Fin.natAdd n i) = _
    simp only [Matrix.mulVec, dotProduct, toRealMat, Fin.append_right, Fin.sum_univ_add,
      Fin.append_left, toReal_zero, zero_mul, Finset.sum_const_zero, zero_add]
    exact hr.symm

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
