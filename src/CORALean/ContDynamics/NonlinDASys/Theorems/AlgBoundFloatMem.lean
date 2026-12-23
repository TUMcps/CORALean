module

public import CORALean.ContDynamics.NonlinDASys.Operations.AlgBoundFloat
public import CORALean.ContDynamics.NonlinDASys.Theorems.AlgModelEncloses
public import CORALean.ContDynamics.NonlinearSys.Theorems.HessRemainderAbstractionError

@[expose] public section

/-!
# `algBoundFloat` holds the deviation of the algebraic variables

`algModel` encloses `reducedAt` (`Encloses.algModel`). At a solution of the constraint the second
part of that field is zero, and its expansion about `(x✱, 0)` with the slope `-I` in `w` reads `0 =
-N g(x✱, y✱, u✱) - w + r` with `r` in the remainder over the boxes. Neither the point nor the
matrices have to solve anything.

## Inputs
* `fm` – float model of `(f, g)` over `(x, y)`
* `sys` – differential-algebraic system
* `P` – point and matrices of the linearization
* `us` – expansion point of the input
* `X` – box of the states
* `W` – box of the deviation
* `U` – box of the inputs
* `x` – state
* `y` – algebraic variables
* `u` – input of the system

## Hypotheses
* `h` – the model encloses the stacked field
* `hx` – the state is in its box
* `hw` – the deviation is in its box
* `hu` – the input is in its box
* `hg` – the constraint holds

## Conclusion
* the deviation is in the box returned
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

/-- A point of a box is in its join with a point, and so is that point. -/
private theorem aux_join {k : ℕ} {X : Interval (Vec 𝕋 k)} (c : Vec 𝕋 k) {x : Vec ℝ k}
    (hx : x ∈ X.toSet) : -- --- CONCL ---
    x ∈ (NonlinDASys.step_joinPoint X c).toSet ∧
      toRealVec c ∈ (NonlinDASys.step_joinPoint X c).toSet := by -- --- PROOF ---
  have h := Interval.mem_vec_iff.mp hx
  constructor <;> refine Interval.mem_vec_iff.mpr fun i => ?_ <;>
    simp only [NonlinDASys.step_joinPoint, toReal_minimum, toReal_maximum]
  · exact ⟨(min_le_left _ _).trans (h i).1, (h i).2.trans (le_max_left _ _)⟩
  · exact ⟨min_le_right _ _, le_max_right _ _⟩

/-- The slope `-I` on `w`, applied. -/
private theorem aux_slope (v : Vec ℝ (n + p)) (i : Fin p) : -- --- CONCL ---
    (Scalar.toRealMat (NonlinDASys.step_algSlope (𝕋 := 𝕋) n p) *ᵥ v) (Fin.natAdd n i) =
      -v (Fin.natAdd n i) := by -- --- PROOF ---
  have hr : ∀ b, Scalar.toRealMat (NonlinDASys.step_algSlope (𝕋 := 𝕋) n p) (Fin.natAdd n i) b =
      if b = Fin.natAdd n i then -1 else 0 := fun b => by
    show toReal (NonlinDASys.step_algSlope (𝕋 := 𝕋) n p (Fin.natAdd n i) b) = _
    rw [NonlinDASys.step_algSlope, Fin.addCases_right]
    split_ifs <;> simp [toReal_neg, toReal_one, toReal_zero]
  simp [Matrix.mulVec, dotProduct, hr]


-- =======================================  MAIN THEOREM  ======================================= --

/-- Where the constraint holds, the deviation `y - y✱ + S (x - x✱)` is in the box returned. -/
theorem NonlinearSys.FloatHessModel.Encloses.algBoundFloat_mem
    {fm : NonlinearSys.FloatHessModel 𝕋 (n + p) m} {sys : NonlinDASys n p m}
    (h : fm.Encloses sys.stacked) {P : NonlinDASys.LoopPoint 𝕋 n p} {us : Vec 𝕋 m}
    {X : Interval (Vec 𝕋 n)} {W : Interval (Vec 𝕋 p)} {U : Interval (Vec 𝕋 m)} {x : Vec ℝ n}
    {y : Vec ℝ p} {u : Vec ℝ m} (hx : x ∈ X.toSet)
    (hw : y - toRealVec P.ys + toRealMat P.S *ᵥ (x - toRealVec P.xs) ∈ W.toSet)
    (hu : u ∈ U.toSet) (hg : sys.g x y u = 0) : -- --- CONCL ---
    ∀ K ∈ NonlinDASys.algBoundFloat fm P us X W U,
      y - toRealVec P.ys + toRealMat P.S *ᵥ (x - toRealVec P.xs) ∈ K.toSet := by -- --- PROOF ---
  intro K hK
  set w := y - toRealVec P.ys + toRealMat P.S *ᵥ (x - toRealVec P.xs) with hwd
  simp only [NonlinDASys.algBoundFloat, Option.mem_def, Interval.materialise_eq] at hK
  split_ifs at hK with hD
  obtain ⟨hDs, hDV⟩ := (Bool.and_eq_true _ _).mp hD
  rw [Option.some.injEq] at hK
  subst hK
  set vs : Vec 𝕋 (n + p) := Fin.append P.xs fun _ => zero with hvs
  -- the point `(x, w)` and the expansion about `(x✱, 0)`
  have hv : Fin.append x w ∈ (X.append W).toSet := by
    refine Interval.mem_vec_iff.mpr fun a => Fin.addCases (fun i => ?_) (fun i => ?_) a
    · simpa [Interval.append] using Interval.mem_vec_iff.mp hx i
    · simpa [Interval.append] using Interval.mem_vec_iff.mp hw i
  have he := (h.algModel P)
  have hrem := (he.hessRemainder_abstractionError (NonlinDASys.step_algSlope n p)
    (fun _ _ => zero) hDV hDs (aux_join vs hv).2 (aux_join us hu).2).encloses _
      (aux_join vs hv).1 u (aux_join us hu).1
  have hf := he.f_mem _ _ hDs _ (Interval.mem_point (α := Vec 𝕋 (n + p)) vs) _
    (Interval.mem_point (α := Vec 𝕋 m) us)
  have hsum := Interval.plus_outer _ _ (Set.add_mem_add hf hrem)
  -- its rows of `w`: the field is zero there
  refine Interval.mem_vec_iff.mpr fun i => ?_
  have hi := Interval.mem_vec_iff.mp hsum (Fin.natAdd n i)
  have hy : toRealVec P.ys - toRealMat P.S *ᵥ (x - toRealVec P.xs) + w = y := by
    rw [hwd]; abel
  have h0 : (sys.reducedAt P).f (Fin.append x w) u (Fin.natAdd n i) = 0 := by
    simp only [NonlinDASys.reducedAt, Fin.append_right, Fin.append_left]
    rw [hy, hg]
    simp
  have hB : (Scalar.toRealMat (fun _ _ => zero : Mat 𝕋 (n + p) m) *ᵥ (u - toRealVec us))
      (Fin.natAdd n i) = 0 := by
    show ∑ j : Fin m, toReal (zero : 𝕋) * (u - toRealVec us) j = 0
    simp [toReal_zero]
  have hw0 : (Fin.append x w - toRealVec vs) (Fin.natAdd n i) = w i := by
    simp [hvs, toRealVec, toReal_zero]
  have key : ((RealImage.realImage vs : Vec ℝ (n + p)) = toRealVec vs) := rfl
  have key' : ((RealImage.realImage us : Vec ℝ m) = toRealVec us) := rfl
  simp only [Pi.add_apply, Pi.sub_apply, key, key'] at hi
  rw [h0, hB, aux_slope, hw0] at hi
  convert hi using 2 <;> ring

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
