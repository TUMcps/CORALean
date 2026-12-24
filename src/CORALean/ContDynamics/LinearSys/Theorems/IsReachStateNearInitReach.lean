module

public import CORALean.ContDynamics.LinearSys.Definitions.IsReachStateNear
public import CORALean.ContDynamics.LinearSys.Definitions.IsReachStepNear
public import CORALean.ContDynamics.LinearSys.Operations.InitReachNear
public import CORALean.ContDynamics.LinearSys.Theorems.ExpIntegralMulVecMemConstantByMatrixNear
public import CORALean.ContDynamics.LinearSys.Theorems.InputReachSubsetParticularTimeVaryingNear
public import CORALean.ContDynamics.LinearSys.Theorems.StepMatricesNearSpec
public import CORALean.ContSet.Conversion.Float.Theorems.AddMemZonotopeWithError
public import CORALean.ContSet.Zonotope.Float.Theorems.AddMemPlus
public import CORALean.ContSet.Zonotope.Float.Theorems.Basic
public import CORALean.ContSet.Zonotope.Float.Theorems.EncloseCutOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.EqZeroOfIsOriginStored
public import CORALean.ContSet.Zonotope.Float.Theorems.ExistsWithoutErrorAdd
public import CORALean.ContSet.Zonotope.Float.Theorems.MemPointZero
public import CORALean.ContSet.Zonotope.Float.Theorems.MemReduce
public import CORALean.ContSet.Zonotope.Float.Theorems.MulVecMemMtimes

@[expose] public section

/-!
# The first step holds the flow and the input's share

The state and the sets of `LinearSys.initReachNear`: the flow over the step is a point between `x₀`
and its end plus the two curvatures.

## Inputs
* `sys` – linear system
* `Δt` – step size
* `η` – Taylor order
* `M` – matrices of the step
* `e` – stored exponential of the step
* `ρ` – zonotope order
* `wf` – whether the algorithm is wrapping-free
* `X` – start set
* `V` – input set
* `p` – constant input, if any
* `x₀` – start state
* `u₀` – value of the constant input

## Hypotheses
* `hM` – matrices of the step
* `hx` – start state in the start set
* `hu` – value in the constant input
* `hu0` – value `0` without a constant input

## Conclusion
* state and sets of step `0`
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic ContSet ContSetLike Pointwise Matrix
open NormedSpace (exp)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

private theorem LinearSys.aux_inputReach_zero (sys : LinearSys 𝕋 n) {r : ℝ} (hr : 0 ≤ r)
    {w : Vec ℝ n}
    (hw : w ∈ sys.inputReach (S := ExactSet) ({0} : Set (Vec ℝ n)) r) : -- --- CONCL ---
    w = 0 := by -- --- PROOF ---
  obtain ⟨u, hu, -, rfl⟩ := hw
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : Vec ℝ n)) fun s hs => ?_]
  · simp
  · rw [Set.uIcc_of_le hr] at hs
    have h0 : u s = 0 := hu s hs
    show _ *ᵥ u s = 0
    rw [h0, Matrix.mulVec_zero]


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearSys.isReachStateNear_initReach (sys : LinearSys 𝕋 n) {Δt : 𝕋} {η : ℕ}
    {M : LinearSys.StepMatricesNear 𝕋 n} (hM : M ∈ sys.stepMatricesNear Δt η) (e : Mat 𝕋 n n)
    (ρ : ℕ) (wf : Bool) {X V : Zonotope (Vec 𝕋 n)} {p : Option (Zonotope (Vec 𝕋 n))}
    {x₀ u₀ : Vec ℝ n} (hx : x₀ ∈ X.toSet) (hu : ∀ P ∈ p, u₀ ∈ P.toSet)
    (hu0 : p = none → u₀ = 0) : -- --- CONCL ---
    sys.IsReachStateNear Δt x₀ u₀ V.toSet wf 0
        (sys.initReachNear Δt η e ρ wf M X V p).state ∧
      sys.IsReachStepNear Δt x₀ u₀ V.toSet 0
        (sys.initReachNear Δt η e ρ wf M X V p) := by -- --- PROOF ---
  obtain ⟨hΔt, -, hW, hE, hFG⟩ := sys.stepMatricesNear_spec M hM
  set A := Scalar.toRealMat sys.A with hA
  set r := toReal Δt with hr
  set L := sys.initReachNear Δt η e ρ wf M X V p with hL
  set Φ := Real.MatExp.expIntegral A with hΦ
  -- the input's share of the step
  have hRV : ∀ w ∈ sys.inputReach (S := ExactSet) V.toSet r, w ∈ L.state.aux.toSet := by
    intro w hw
    show w ∈ Zonotope.toSet (if V.isOriginStored then _ else _)
    split_ifs with ho
    · refine Zonotope.mem_point_zero (sys.aux_inputReach_zero hΔt.le ?_)
      obtain ⟨v, hv, hm, h⟩ := hw
      exact ⟨v, fun s hs => Zonotope.eq_zero_of_isOriginStored ho (hv s hs), hm, h⟩
    · exact Zonotope.mem_reduce (sys.inputReach_subset_particularTimeVaryingNear hΔt M hW V hw) ρ
  -- the constant input's share
  have htr : Φ r *ᵥ u₀ ∈ L.state.trans.toSet := by
    cases p with
    | none =>
      have h0 : u₀ = 0 := hu0 rfl
      exact Zonotope.mem_point_zero (by rw [h0, Matrix.mulVec_zero])
    | some p => exact sys.expIntegral_mulVec_mem_constantByMatrixNear hΔt M hW p (hu p rfl)
  -- the end of the step
  have hflow : sys.affineFlow x₀ u₀ r = exp (r • A) *ᵥ x₀ + Φ r *ᵥ u₀ := rfl
  have hHtp := Zonotope.add_mem_plus (Zonotope.mtimesNear_outer e hE hx) htr
  have htp : sys.affineFlow x₀ u₀ r ∈ L.state.homTp.toSet := Zonotope.mem_reduce hHtp ρ
  -- the flow over the step
  have hti : ∀ s, 0 ≤ s → s ≤ r → sys.affineFlow x₀ u₀ s ∈ L.state.hom.toSet := by
    intro s h0 h1
    obtain ⟨hF, hG⟩ := hFG s h0 h1
    -- the chord between start and end, and the two curvatures
    set lam := s / r with hlam
    have hl0 : 0 ≤ lam := div_nonneg h0 hΔt.le
    have hl1 : lam ≤ 1 := (div_le_one hΔt).mpr h1
    have hlin := Zonotope.encloseCut_outer X _
      ⟨x₀, hx, _, hHtp, 1 - lam, ⟨by linarith, by linarith⟩, by rw [sub_sub_cancel]⟩
    have hH := Zonotope.add_mem_plus hlin (Zonotope.mulVec_mem_mtimes hF hx)
    have hs : sys.affineFlow x₀ u₀ s = ((1 - lam) • x₀ + lam • (exp (r • A) *ᵥ x₀ + Φ r *ᵥ u₀)
        + (exp (s • A) - 1 - lam • (exp (r • A) - 1)) *ᵥ x₀) + (Φ s - lam • Φ r) *ᵥ u₀ := by
      simp only [LinearSys.affineFlow, Matrix.sub_mulVec, smul_mulVec, Matrix.one_mulVec, sub_smul,
        smul_sub, one_smul, smul_add]
      abel
    -- without a constant input its curvature is `0`
    cases p with
    | none =>
      have h0 : u₀ = 0 := hu0 rfl
      have : (Φ s - lam • Φ r) *ᵥ u₀ = 0 := by rw [h0, Matrix.mulVec_zero]
      rw [hs, this, add_zero]
      exact Zonotope.mem_reduce hH ρ
    | some p =>
      rw [hs]
      exact Zonotope.mem_reduce (Zonotope.add_mem_plus hH (Zonotope.mulVec_mem_mtimes hG
          (hu p rfl))) ρ
  have c1 : ((0 + 1 : ℕ) : ℝ) * r = r := by push_cast; ring
  have c0 : ∀ s : ℝ, ((0 : ℕ) : ℝ) * r + s = s := fun s => by push_cast; ring
  -- the parts of the invariant with the shift `0`
  refine ⟨⟨0, Φ r *ᵥ u₀, fun _ => rfl, fun s h0 h1 => ?_, ?_, fun w hw => ?_, fun w hw => ?_, htr,
    by rw [Matrix.mulVec_zero]⟩, fun w hw => ⟨fun s h0 h1 => ?_, ?_⟩⟩
  · rw [c0, sub_zero]; exact hti s h0 h1
  · rw [c1, sub_zero]; exact htp
  · have : exp ((((0 : ℕ) : ℝ) * r) • A) = 1 := by rw [Nat.cast_zero, zero_mul, zero_smul,
      NormedSpace.exp_zero]
    rw [this, Matrix.one_mulVec]; exact hRV w hw
  · rw [c1] at hw
    rw [zero_add]
    cases wf with
    | false => exact hRV w hw
    | true =>
      obtain ⟨y, hy, z, hz, rfl⟩ := Zonotope.exists_withoutError_add (hRV w hw)
      exact Interval.add_mem_zonotopeWithError hy hz
  · rw [c1] at hw
    rw [c0]; exact Zonotope.add_mem_plus (hti s h0 h1) (hRV w hw)
  · rw [c1] at hw ⊢
    exact Zonotope.add_mem_plus htp (hRV w hw)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
