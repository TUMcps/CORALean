module

public import CORALean.ContDynamics.NonlinearSys.Operations.StatesToInputsFloat
public import CORALean.ContSet.Interval.Float.Theorems.Basic

@[expose] public section

/-!
# `statesToInputs` encloses the field of the states kept

A point `x ∈ X` with an input `(w, v)` is the point `((x, w), v)` of the model's boxes, so every
statement about the given field holds for its first components: the slope and the expansion have the
same matrices, their columns regrouped, and a state near `X` is near `X × W` with `w` in `W`.

## Inputs
* `fm` – float model with Hessians
* `sys` – system it encloses
* `sys'` – system of the states kept

## Hypotheses
* `h` – the model encloses the system
* `hsys` – the field of `sys'` is the first components of that of `sys`

## Conclusion
* the model of the states kept encloses `sys'`
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float Matrix

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n p m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The first `p` inputs, and the last `m`. -/
private def aux_w (v : Vec ℝ (p + m)) : Vec ℝ p := fun i => v (Fin.castAdd m i)
@[inherit_doc aux_w]
private def aux_v (v : Vec ℝ (p + m)) : Vec ℝ m := fun i => v (Fin.natAdd p i)

/-- The state `(x, w)` is in the box of the states. -/
private theorem aux_mem {X : Interval (Vec 𝕋 n)} {V : Interval (Vec 𝕋 (p + m))} {x : Vec ℝ n}
    {v : Vec ℝ (p + m)} (hx : x ∈ X.toSet) (hv : v ∈ V.toSet) :
    Fin.append x (aux_w v) ∈ (NonlinearSys.step_innerStates X V).toSet ∧
      aux_v v ∈ (NonlinearSys.step_innerInputs V).toSet := by
  refine ⟨Interval.mem_vec_iff.mpr fun i => ?_, fun i => hv (Fin.natAdd p i)⟩
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simpa [NonlinearSys.step_innerStates] using Interval.mem_vec_iff.mp hx i
  · simpa [NonlinearSys.step_innerStates, aux_w] using Interval.mem_vec_iff.mp hv (Fin.castAdd m i)

/-- A difference of stacked vectors, block by block. -/
private theorem aux_sub (x x' : Vec ℝ n) (w w' : Vec ℝ p) :
    Fin.append x w - Fin.append x' w' = Fin.append (x - x') (w - w') := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

/-- The first rows of `J (x, w) + J_u v`, by the regrouped blocks. -/
private theorem aux_mulVec (J : Mat ℝ (n + p) (n + p)) (Ju : Mat ℝ (n + p) m) (x : Vec ℝ n)
    (v : Vec ℝ (p + m)) (i : Fin n) : -- --- CONCL ---
    (J *ᵥ Fin.append x (aux_w v) + Ju *ᵥ aux_v v) (Fin.castAdd p i) =
      ((fun i j => J (Fin.castAdd p i) (Fin.castAdd p j) : Mat ℝ n n) *ᵥ x +
        (fun i => Fin.append (fun j => J (Fin.castAdd p i) (Fin.natAdd n j))
          (Ju (Fin.castAdd p i)) : Mat ℝ n (p + m)) *ᵥ v) i := by -- --- PROOF ---
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_add, aux_w, aux_v, add_assoc]

/-- The regrouped blocks are in the regrouped boxes. -/
private theorem aux_jac {fm : NonlinearSys.FloatHessModel 𝕋 (n + p) m} {X : Interval (Vec 𝕋 n)}
    {V : Interval (Vec 𝕋 (p + m))} {J : Mat ℝ (n + p) (n + p)} {Ju : Mat ℝ (n + p) m}
    (hJ : J ∈ (fm.jacX (NonlinearSys.step_innerStates X V)
      (NonlinearSys.step_innerInputs V)).toSet)
    (hJu : Ju ∈ (fm.jacU (NonlinearSys.step_innerStates X V)
      (NonlinearSys.step_innerInputs V)).toSet) : -- --- CONCL ---
    (fun i j => J (Fin.castAdd p i) (Fin.castAdd p j) : Mat ℝ n n) ∈
        (fm.statesToInputs.jacX X V).toSet ∧
      (fun i => Fin.append (fun j => J (Fin.castAdd p i) (Fin.natAdd n j))
        (Ju (Fin.castAdd p i)) : Mat ℝ n (p + m)) ∈
        (fm.statesToInputs.jacU X V).toSet := by -- --- PROOF ---
  refine ⟨Interval.mem_mat_iff.mpr fun i j => Interval.mem_mat_iff.mp hJ _ _,
    Interval.mem_mat_iff.mpr fun i j => ?_⟩
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simpa [NonlinearSys.FloatHessModel.statesToInputs] using Interval.mem_mat_iff.mp hJ
      (Fin.castAdd p i) (Fin.natAdd n j)
  · simpa [NonlinearSys.FloatHessModel.statesToInputs] using Interval.mem_mat_iff.mp hJu
      (Fin.castAdd p i) j

/-- The stacked vector `(x, v)` is `((x, w), v')`, grouped otherwise. -/
private theorem aux_assoc (x : Vec ℝ n) (v : Vec ℝ (p + m))
    (a : Fin (n + (p + m))) : -- --- CONCL ---
    Fin.append (Fin.append x (aux_w v)) (aux_v v) (Fin.cast (Nat.add_assoc n p m).symm a) =
      Fin.append x v a := by -- --- PROOF ---
  refine Fin.addCases (fun i => ?_) (fun i => Fin.addCases (fun j => ?_) (fun j => ?_) i) a
  · rw [show Fin.cast (Nat.add_assoc n p m).symm (Fin.castAdd (p + m) i) =
      Fin.castAdd m (Fin.castAdd p i) from Fin.ext rfl]
    simp
  · rw [show Fin.cast (Nat.add_assoc n p m).symm (Fin.natAdd n (Fin.castAdd m j)) =
      Fin.castAdd m (Fin.natAdd n j) from Fin.ext rfl]
    simp [aux_w]
  · rw [show Fin.cast (Nat.add_assoc n p m).symm (Fin.natAdd n (Fin.natAdd p j)) =
      Fin.natAdd (n + p) j from Fin.ext (by simp [Nat.add_assoc])]
    simp [aux_v]

/-- A quadratic form after a renumbering of the variables. -/
private theorem aux_quad {k l : ℕ} (h : k = l) (H : Mat ℝ l l) (z : Vec ℝ l) :
    (fun a => z (Fin.cast h a)) ⬝ᵥ ((fun a b => H (Fin.cast h a) (Fin.cast h b) : Mat ℝ k k) *ᵥ
      fun a => z (Fin.cast h a)) = z ⬝ᵥ (H *ᵥ z) := by
  subst h
  rfl


-- =======================================  MAIN THEOREM  ======================================= --

/-- The model of the states kept encloses their field. -/
theorem NonlinearSys.FloatHessModel.Encloses.statesToInputs
    {fm : NonlinearSys.FloatHessModel 𝕋 (n + p) m} {sys : NonlinearSys (n + p) m}
    (h : fm.Encloses sys) {sys' : NonlinearSys n (p + m)} (hsys : ∀ x v, sys'.f x v = fun i =>
      sys.f (Fin.append x fun j => v (Fin.castAdd m j)) (fun j => v (Fin.natAdd p j))
        (Fin.castAdd p i)) : -- --- CONCL ---
    fm.statesToInputs.Encloses sys' := by -- --- PROOF ---
  replace hsys : ∀ x v, sys'.f x v = fun i =>
    sys.f (Fin.append x (aux_w v)) (aux_v v) (Fin.castAdd p i) := hsys
  refine ⟨⟨fun X V hD x hx v hv => ?_, fun X V hD x hx x' hx' v hv v' hv' => ?_,
    fun X V hD => ?_⟩, fun X V xs vs hD hDs hxs hvs x hx v hv => ?_⟩
  -- 1. the field
  · rw [hsys]
    exact Interval.mem_vec_iff.mpr fun i => Interval.mem_vec_iff.mp
      (h.f_mem _ _ hD _ (aux_mem hx hv).1 _ (aux_mem hx hv).2) (Fin.castAdd p i)
  -- 2. the slope
  · obtain ⟨J, hJ, Ju, hJu, he⟩ := h.slope_mem _ _ hD _ (aux_mem hx hv).1 _ (aux_mem hx' hv').1
      _ (aux_mem hx hv).2 _ (aux_mem hx' hv').2
    refine ⟨_, (aux_jac hJ hJu).1, _, (aux_jac hJ hJu).2, ?_⟩
    rw [hsys, hsys]
    funext i
    rw [← aux_mulVec, show aux_w (v - v') = aux_w v - aux_w v' from rfl,
      show aux_v (v - v') = aux_v v - aux_v v' from rfl, ← aux_sub, ← he]
    rfl
  -- 3. Lipschitz near the box: `w` does not move
  · obtain ⟨r, hr, K, hK, hlip⟩ := h.lipschitz_near _ _ hD
    have hno : ∀ (x x' : Vec ℝ n) (w : Vec ℝ p),
        ‖Fin.append x w - Fin.append x' w‖ ≤ ‖x - x'‖ := by
      intro x x' w
      rw [aux_sub, sub_self]
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simpa using norm_le_pi_norm (x - x') i
      · simp
    -- so a state near `X` stays near `X × W`
    have hmem : ∀ x ∈ Metric.thickening r X.toSet, ∀ v ∈ V.toSet, Fin.append x (aux_w v) ∈
        Metric.thickening r (NonlinearSys.step_innerStates X V).toSet := by
      intro x hx v hv
      obtain ⟨y, hy, hxy⟩ := Metric.mem_thickening_iff.mp hx
      refine Metric.mem_thickening_iff.mpr ⟨_, (aux_mem hy hv).1, ?_⟩
      rw [dist_eq_norm] at hxy ⊢
      exact (hno _ _ _).trans_lt hxy
    refine ⟨r, hr, K, hK, fun x hx x' hx' v hv => ?_⟩
    rw [hsys, hsys]
    -- the first components are at most the whole
    refine le_trans ?_ ((hlip _ (hmem x hx v hv) _ (hmem x' hx' v hv) _
      (fun i => hv (Fin.natAdd p i))).trans
      (mul_le_mul_of_nonneg_left (hno _ _ _) hK))
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
      norm_le_pi_norm (sys.f (Fin.append x (aux_w v)) (aux_v v) -
        sys.f (Fin.append x' (aux_w v)) (aux_v v)) (Fin.castAdd p i)
  -- 4. the expansion, the point box being that of the stacked point
  · set zs : Vec 𝕋 (n + p) := Fin.append xs fun i => vs (Fin.castAdd m i)
    set us : Vec 𝕋 m := fun i => vs (Fin.natAdd p i)
    have hzs : toRealVec zs = Fin.append (toRealVec xs) (aux_w (toRealVec vs)) := by
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [zs, toRealVec, aux_w]
    have hms := aux_mem hxs hvs
    rw [← hzs] at hms
    obtain ⟨J, hJ, Ju, hJu, H, hH, he⟩ := h.taylor_mem _ _ zs us hD hDs hms.1 hms.2 _
      (aux_mem hx hv).1 _ (aux_mem hx hv).2
    have hj := aux_jac (fm := fm) (X := Interval.point xs) (V := Interval.point vs) hJ hJu
    -- the same matrices, their variables grouped otherwise
    refine ⟨_, hj.1, _, hj.2, fun i a b => H (Fin.castAdd p i)
      (Fin.cast (Nat.add_assoc n p m).symm a) (Fin.cast (Nat.add_assoc n p m).symm b),
      fun i => Interval.mem_mat_iff.mpr fun a b => Interval.mem_mat_iff.mp (hH _) _ _, ?_⟩
    rw [hsys, hsys]
    funext i
    have hi := congrFun he (Fin.castAdd p i)
    rw [Pi.add_apply, hzs, aux_sub, show toRealVec us = aux_v (toRealVec vs) from rfl,
      show aux_w v - aux_w (toRealVec vs) = aux_w (v - toRealVec vs) from rfl,
      show aux_v v - aux_v (toRealVec vs) = aux_v (v - toRealVec vs) from rfl, aux_mulVec] at hi
    refine hi.trans ?_
    -- the quadratic form too
    have hq := aux_quad (Nat.add_assoc n p m).symm (H (Fin.castAdd p i)) (Fin.append (Fin.append
      (x - toRealVec xs) (aux_w (v - toRealVec vs))) (aux_v (v - toRealVec vs)))
    rw [funext (aux_assoc _ _)] at hq
    rw [← hq]
    rfl

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
