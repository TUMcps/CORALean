module

public import CORALean.ContDynamics.NonlinearSysDT.Definitions.FloatJacModelEnclosesAt
public import CORALean.ContDynamics.NonlinearSysDT.Operations.ComputeGO
public import CORALean.ContDynamics.NonlinearSysDT.Operations.ComputeGOFloat
public import CORALean.ContSet.Interval.Float.Operations.DescProd
public import CORALean.ContSet.Interval.Float.Theorems.MatMulOuter
public import CORALean.ContSet.Interval.Float.Theorems.MatPowOuter
public import CORALean.ContSet.Interval.Float.Theorems.MemPoint
public import CORALean.Global.DescProd

@[expose] public section

/-!
# The float GO parameters enclose the real ones, where the models hold

`computeGOFloat_outer` with the models enclosing the field and the output equation on the boxes of
the reference run up to `k` only, the only ones the parameters of the time point `k` read. An outer
statement.

## Inputs
* `sys` – system
* `fm` – float field model
* `om` – float output model
* `x0` – initial point
* `u_ref` – reference input
* `k` – step
* `j` – earlier step

## Hypotheses
* `hf` – field model encloses field on the run
* `ho` – output model encloses output on the run

## Conclusion
* every real parameter lies in its float enclosure
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Matrix CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

namespace Float
section
variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}

/-- `Interval.descProd` encloses the product of matrices in the boxes up to the first factor. -/
private theorem Interval.aux_descProd_outer (A : ℕ → Interval (Mat 𝕋 n n)) {M : ℕ → Mat ℝ n n}
    (hi d : ℕ) (hM : ∀ k ≤ hi, M k ∈ (A k).toSet) : -- --- CONCL ---
    CORALean.descProd M hi d ∈ (Interval.descProd A hi d).toSet := by -- --- PROOF ---
  induction d generalizing hi with
  | zero =>
    -- the empty product is the identity, `matPow`'s zeroth power
    have h := Interval.matPow_outer (A hi) (hM hi le_rfl) 0
    rw [pow_zero] at h
    exact h
  | succ d ih =>
    -- one more factor on the left
    show M hi * CORALean.descProd M (hi - 1) d ∈
      (Interval.matMul (A hi) (Interval.descProd A (hi - 1) d)).materialiseMat.toSet
    rw [Interval.materialiseMat_eq]
    exact Interval.matMul_outer _ _ (hM hi le_rfl)
      (ih (hi - 1) fun k hk => hM k (hk.trans (Nat.sub_le _ _)))

end
end Float


-- =======================================  MAIN THEOREM  ======================================= --

theorem NonlinearSysDT.computeGOFloat_outer_of_enclosesAt (sys : NonlinearSysDT n m)
    {fm : NonlinearSysDT.FloatJacModel 𝕋 n m n} {om : NonlinearSysDT.FloatJacModel 𝕋 n m sys.q}
    (x0 : Vec 𝕋 n) (u_ref : ℕ → Vec 𝕋 m) {k : ℕ}
    (hf : ∀ i ≤ k, fm.EnclosesAt sys.f (NonlinearSysDT.simulateBoxFloat ⟨fm.f⟩ x0 u_ref i)
      (Interval.point (u_ref i)))
    (ho : ∀ i ≤ k, om.EnclosesAt sys.g (NonlinearSysDT.simulateBoxFloat ⟨fm.f⟩ x0 u_ref i)
      (Interval.point (u_ref i))) (j : ℕ) : -- --- CONCL ---
    let G := sys.computeGO (toRealVec x0) (fun i => toRealVec (u_ref i))
    let F := NonlinearSysDT.computeGOFloat fm om x0 u_ref
    G.x k ∈ (F.x k).toSet ∧ G.y k ∈ (F.y k).toSet ∧ G.A k ∈ (F.A k).toSet ∧
      G.B k j ∈ (F.B k j).toSet ∧ G.F k j ∈ (F.F k j).toSet ∧
      G.C k ∈ (F.C k).toSet ∧ G.D k j ∈ (F.D k j).toSet ∧
      G.E k j ∈ (F.E k j).toSet := by -- --- PROOF ---
  intro G F
  -- a stored zero matrix reads as the zero matrix
  have hz : ∀ {a b : ℕ}, (0 : Mat ℝ a b) ∈
      (Interval.point (show Mat 𝕋 a b from fun _ _ => zero)).toSet := fun {a b} => by
    have h : toRealMat (show Mat 𝕋 a b from fun _ _ => zero) = 0 := by
      funext i l
      simp [toRealMat, toReal_zero]
    rw [← h]
    exact Interval.mem_point _
  -- the stored selection matrices read as `stackFst` and `stackSnd`
  have hIx : stackFst n sys.q ∈ (Interval.point (show Mat 𝕋 n (n + sys.q) from fun i l =>
      if l.val = i.val then (one : 𝕋) else zero)).toSet := by
    have h : toRealMat (show Mat 𝕋 n (n + sys.q) from fun i l =>
        if l.val = i.val then (one : 𝕋) else zero) = stackFst n sys.q := by
      funext i l
      simp only [toRealMat, stackFst, Matrix.of_apply]
      split_ifs <;> simp [toReal_one, toReal_zero]
    rw [← h]
    exact Interval.mem_point _
  have hIy : stackSnd n sys.q ∈ (Interval.point (show Mat 𝕋 sys.q (n + sys.q) from fun i l =>
      if l.val = n + i.val then (one : 𝕋) else zero)).toSet := by
    have h : toRealMat (show Mat 𝕋 sys.q (n + sys.q) from fun i l =>
        if l.val = n + i.val then (one : 𝕋) else zero) = stackSnd n sys.q := by
      funext i l
      simp only [toRealMat, stackSnd, Matrix.of_apply]
      split_ifs <;> simp [toReal_one, toReal_zero]
    rw [← h]
    exact Interval.mem_point _
  -- the reference run lies in the boxes, the reference input in its point boxes
  have hu : ∀ i, toRealVec (u_ref i) ∈ (Interval.point (u_ref i)).toSet :=
    fun i => Interval.mem_point (u_ref i)
  have hx : ∀ i ≤ k, sys.refState (toRealVec x0) (fun i => toRealVec (u_ref i)) i ∈
      (NonlinearSysDT.simulateBoxFloat ⟨fm.f⟩ x0 u_ref i).toSet := fun i => by
    induction i with
    | zero => exact fun _ => Interval.mem_point x0
    | succ i ih => exact fun h => (hf i (by omega)).f_mem _ (ih (by omega)) _ (hu i)
  -- the Jacobians at the reference run lie in the models' interval matrices
  have hA : ∀ i ≤ k, jacobianMat (fun x => sys.f x (toRealVec (u_ref i)))
      (sys.refState (toRealVec x0) (fun i => toRealVec (u_ref i)) i) ∈
      (fm.jacX (NonlinearSysDT.simulateBoxFloat ⟨fm.f⟩ x0 u_ref i)
        (Interval.point (u_ref i))).toSet :=
    fun i hi => (hf i hi).jacX_mem _ (hx i hi) _ (hu i)
  have hB : ∀ i ≤ k, jacobianMat (fun u => sys.f
      (sys.refState (toRealVec x0) (fun i => toRealVec (u_ref i)) i) u) (toRealVec (u_ref i)) ∈
      (fm.jacU (NonlinearSysDT.simulateBoxFloat ⟨fm.f⟩ x0 u_ref i)
        (Interval.point (u_ref i))).toSet :=
    fun i hi => (hf i hi).jacU_mem _ (hx i hi) _ (hu i)
  -- and those of the output equation in its model's
  have hC : ∀ i ≤ k, jacobianMat (fun x => sys.g x (toRealVec (u_ref i)))
      (sys.refState (toRealVec x0) (fun i => toRealVec (u_ref i)) i) ∈
      (om.jacX (NonlinearSysDT.simulateBoxFloat ⟨fm.f⟩ x0 u_ref i)
        (Interval.point (u_ref i))).toSet :=
    fun i hi => (ho i hi).jacX_mem _ (hx i hi) _ (hu i)
  have hD : ∀ i ≤ k, jacobianMat (fun u => sys.g
      (sys.refState (toRealVec x0) (fun i => toRealVec (u_ref i)) i) u) (toRealVec (u_ref i)) ∈
      (om.jacU (NonlinearSysDT.simulateBoxFloat ⟨fm.f⟩ x0 u_ref i)
        (Interval.point (u_ref i))).toSet :=
    fun i hi => (ho i hi).jacU_mem _ (hx i hi) _ (hu i)
  -- so do their products, and every parameter is a product of these
  have hP := fun hi d (h : hi ≤ k) =>
    Interval.aux_descProd_outer _ hi d fun i hi' => hA i (hi'.trans h)
  simp only [G, F, NonlinearSysDT.computeGO, NonlinearSysDT.computeGOFloat]
  refine ⟨hx k le_rfl, (ho k le_rfl).f_mem _ (hx k le_rfl) _ (hu k),
    Interval.matMul_outer _ _ (hA k le_rfl) (hP _ _ (Nat.sub_le _ _)),
    ?_, ?_, Interval.matMul_outer _ _ (hC k le_rfl) (hP _ _ (Nat.sub_le _ _)), ?_, ?_⟩
  · -- `B{k,j}`: the product times `B_lin j` up to the diagonal, zero beyond
    split_ifs with h
    · exact Interval.matMul_outer _ _ (hP _ _ le_rfl) (hB j h)
    · exact hz
  · -- `F{k,j}`: the product times the selection of `L_x`
    split_ifs
    · exact Interval.matMul_outer _ _ (hP _ _ le_rfl) hIx
    · exact hz
  · -- `D{k,j}`: `C_lin k` times the product times `B_lin j` below, `D_lin k` on the diagonal
    split_ifs with h h'
    · exact Interval.matMul_outer _ _ (Interval.matMul_outer _ _ (hC k le_rfl)
        (hP _ _ (Nat.sub_le _ _))) (hB j h.le)
    · subst h'
      exact hD _ le_rfl
    · exact hz
  · -- `E{k,j}`: the same with the selections of `L_x` and `L_y`
    split_ifs
    · exact Interval.matMul_outer _ _ (Interval.matMul_outer _ _ (hC k le_rfl)
        (hP _ _ (Nat.sub_le _ _))) hIx
    · exact hIy
    · exact hz

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
