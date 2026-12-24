module

public import CORALean.ContDynamics.LinearSys.Definitions.IsReachStateNear
public import CORALean.ContDynamics.LinearSys.Operations.PostNear
public import CORALean.ContDynamics.LinearSys.Theorems.AffineFlowAdd
public import CORALean.ContDynamics.LinearSys.Theorems.InputReachSeparationSubset
public import CORALean.ContSet.Conversion.Float.Theorems.AddMemZonotopeWithError
public import CORALean.ContSet.Interval.Float.Theorems.PlusOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.AddMemPlus
public import CORALean.ContSet.Zonotope.Float.Theorems.Basic
public import CORALean.ContSet.Zonotope.Float.Theorems.ExistsWithoutErrorAdd
public import CORALean.ContSet.Zonotope.Float.Theorems.MemReduce
public import CORALean.ContSet.Zonotope.Float.Theorems.MtimesNearOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.ToRealVecMemPoint

@[expose] public section

/-!
# A later step keeps what the state holds

If the state after step `k` holds the flow and the input's share, so does the state
`LinearSys.postNear` returns after step `k + 1`. The wrapping-free step moves the rest `τ - c` of
the constant part to the box, so the rest for the next step must be mapped by `e^{AΔt}`.

## Inputs
* `sys` – linear system
* `Δt` – step size
* `x₀` – start state
* `u₀` – constant input
* `V` – input set
* `wf` – whether the algorithm is wrapping-free
* `k` – number of the step
* `st` – state
* `e` – stored exponential of the step
* `E` – enclosure of the exponential
* `ρ` – zonotope order

## Hypotheses
* `hΔt` – positive step size
* `hV` – bounded input set
* `h` – state after step `k`
* `hE` – `E` holds `e^{AΔt}`

## Conclusion
* state after step `k + 1`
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

private theorem aux_exp_add (A : Mat ℝ n n) (a b : ℝ) (v : Vec ℝ n) :
    exp ((a + b) • A) *ᵥ v = exp (b • A) *ᵥ (exp (a • A) *ᵥ v) := by
  rw [Matrix.mulVec_mulVec, ← Matrix.exp_add_of_commute _ _
    ((Commute.refl A).smul_left b |>.smul_right a), ← add_smul, add_comm]

private theorem aux_mem_shift {B : Interval (Vec 𝕋 n)} {y : Vec ℝ n} (hy : y ∈ B.toSet)
    (c : Vec 𝕋 n) : y - toRealVec c ∈ (⟨fun i => subDown (B.inf i) (c i),
      fun i => subUp (B.sup i) (c i)⟩ : Interval (Vec 𝕋 n)).toSet := fun i => by
  have h1 := subDown_le_sub (B.inf i) (c i)
  have h2 := sub_le_subUp (B.sup i) (c i)
  have h3 : toReal (B.inf i) ≤ y i ∧ y i ≤ toReal (B.sup i) := hy i
  show toReal (subDown (B.inf i) (c i)) ≤ y i - toReal (c i)
    ∧ y i - toReal (c i) ≤ toReal (subUp (B.sup i) (c i))
  constructor <;> linarith [h3.1, h3.2]

private theorem aux_mem_centered {Z : Zonotope (Vec 𝕋 n)} {y : Vec ℝ n}
    (hy : y ∈ Z.toSet) : -- --- CONCL ---
    y - toRealVec Z.c
      ∈ ({ Z with c := fun _ => zero } : Zonotope (Vec 𝕋 n)).toSet := by -- --- PROOF ---
  obtain ⟨y, ⟨β, hβ, hy⟩, z, hz, h⟩ := hy
  refine ⟨y - toRealVec Z.c, ⟨β, hβ, ?_⟩, z, hz, ?_⟩
  · rw [hy]
    have h00 : toRealVec (fun _ : Fin n => (zero : 𝕋)) = 0 := funext fun i => toReal_zero
    show toRealVec Z.c + _ - toRealVec Z.c = toRealVec (fun _ : Fin n => (zero : 𝕋)) + _
    rw [h00, zero_add, add_sub_cancel_left]
    rfl
  · show y - toRealVec Z.c + z = _
    rw [← h]; show _ = y + z - _; abel


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearSys.isReachStateNear_post (sys : LinearSys 𝕋 n) {Δt : 𝕋} (hΔt : 0 < toReal Δt)
    {x₀ u₀ : Vec ℝ n} {V : Set (Vec ℝ n)} (hV : Bornology.IsBounded V) {wf : Bool} {k : ℕ}
    {st : LinearSys.ReachStateNear 𝕋 n} (h : sys.IsReachStateNear Δt x₀ u₀ V wf k st)
    (e : Mat 𝕋 n n) {E : Interval (Mat 𝕋 n n)}
    (hE : exp (toReal Δt • Scalar.toRealMat sys.A) ∈ E.toSet) (ρ : ℕ) : -- --- CONCL ---
    sys.IsReachStateNear Δt x₀ u₀ V wf (k
      + 1) (LinearSys.postNear e E ρ wf st).state := by -- --- PROOF ---
  obtain ⟨d, τ, hd, hhom, htp, haux, hpar, hτ, hdτ⟩ := h
  set A := Scalar.toRealMat sys.A with hA
  set r := toReal Δt with hr
  have hk0 : (0 : ℝ) ≤ k * r := mul_nonneg (Nat.cast_nonneg k) hΔt.le
  have hk1 : (0 : ℝ) ≤ (k + 1 : ℕ) * r := mul_nonneg (Nat.cast_nonneg _) hΔt.le
  have hexp : ∀ (a b : ℝ) (v : Vec ℝ n), exp ((a + b) • A) *ᵥ v
      = exp (b • A) *ᵥ (exp (a • A) *ᵥ v) := aux_exp_add A
  -- the images of the propagated sets
  have ehom : ∀ s, 0 ≤ s → s ≤ r → exp (r • A) *ᵥ (sys.affineFlow x₀ u₀ (k * r + s) - d)
      ∈ (Zonotope.mtimesNear e E st.hom).toSet := fun s h1 h2 =>
    Zonotope.mtimesNear_outer e hE (hhom s h1 h2)
  have ehtp := Zonotope.mtimesNear_outer e hE htp
  have eaux : ∀ w ∈ sys.inputReach (S := ExactSet) V r,
      exp (((k + 1 : ℕ) * r) • A) *ᵥ w ∈ (Zonotope.mtimesNear e E st.aux).toSet := fun w hw => by
    have := Zonotope.mtimesNear_outer e hE (haux w hw)
    rwa [← hexp, show (k : ℝ) * r + r = (k + 1 : ℕ) * r by push_cast; ring] at this
  -- the flow one step on
  have flow : ∀ t, 0 ≤ t → sys.affineFlow x₀ u₀ (t + r) - (d + τ)
      = exp (r • A) *ᵥ (sys.affineFlow x₀ u₀ t - d) := fun t ht => by
    rw [sys.affineFlow_add x₀ u₀ ht hΔt.le, Matrix.mulVec_sub, ← hdτ]; abel
  have t1 : ∀ s, ((k + 1 : ℕ) : ℝ) * r + s = (k * r + s) + r := fun s => by push_cast; ring
  have t2 : ((k + 1 + 1 : ℕ) : ℝ) * r = (k + 1 : ℕ) * r + r := by push_cast; ring
  have sep : ∀ w ∈ sys.inputReach (S := ExactSet) V ((k + 1 + 1 : ℕ) * r),
      ∃ a ∈ sys.inputReach (S := ExactSet) V r, ∃ b ∈ sys.inputReach (S := ExactSet) V
        ((k + 1 : ℕ) * r), exp (((k + 1 : ℕ) * r) • A) *ᵥ a + b = w := fun w hw => by
    rw [t2, add_comm] at hw
    obtain ⟨_, ⟨a, ha, rfl⟩, b, hb, h⟩ :=
      sys.inputReach_separation_subset (S := ExactSet) (U := V) hΔt.le hk1 hV hw
    exact ⟨a, ha, b, hb, h⟩
  cases wf with
  | false =>
    -- `standard`: no shift, the constant part is added in full
    have hd0 := hd rfl
    subst hd0
    have hτ' : Real.MatExp.expIntegral A r *ᵥ u₀ = τ := by simpa using hdτ
    refine ⟨0, τ, fun _ => rfl, fun s h1 h2 => ?_, ?_, fun w hw => eaux w hw, fun w hw => ?_, hτ,
      hdτ⟩
    · have h := Zonotope.mem_reduce (Zonotope.add_mem_plus (ehom s h1 h2) hτ) ρ
      rwa [← flow _ (add_nonneg hk0 h1), ← t1, zero_add, sub_add_cancel,
        ← sub_zero (sys.affineFlow _ _ _)] at h
    · have h := Zonotope.mem_reduce (Zonotope.add_mem_plus ehtp hτ) ρ
      rwa [← flow _ hk1, ← t2, zero_add, sub_add_cancel, ← sub_zero (sys.affineFlow _ _ _)] at h
    · obtain ⟨a, ha, b, hb, rfl⟩ := sep w hw
      have h := Zonotope.mem_reduce (Zonotope.add_mem_plus (hpar b hb) (eaux a ha)) ρ
      rwa [add_assoc, add_comm b] at h
  | true =>
    -- wrapping-free: the center is added, the rest of the constant part goes to the box
    set c := toRealVec st.trans.c with hc
    have hcm := Zonotope.toRealVec_mem_point (𝕋 := 𝕋) st.trans.c
    refine ⟨d + τ - c, c + exp (r • A) *ᵥ (τ - c), fun h => absurd h (by simp), fun s h1 h2 => ?_,
      ?_, fun w hw => eaux w hw, fun w hw => ?_, ?_, ?_⟩
    · have h := Zonotope.add_mem_plus (ehom s h1 h2) hcm
      rwa [← flow _ (add_nonneg hk0 h1), ← t1, ← hc,
        show ∀ a b c : Vec ℝ n, a - b + c = a - (b - c) from fun a b c => by abel] at h
    · have h := Zonotope.add_mem_plus ehtp hcm
      rwa [← flow _ hk1, ← t2, ← hc,
        show ∀ a b c : Vec ℝ n, a - b + c = a - (b - c) from fun a b c => by abel] at h
    -- the box: every summand splits into its box and its error box
    · obtain ⟨a, ha, b, hb, rfl⟩ := sep w hw
      obtain ⟨y1, hy1, z1, hz1, e1⟩ := Zonotope.exists_withoutError_add (hpar b hb)
      obtain ⟨y2, hy2, z2, hz2, e2⟩ := Zonotope.exists_withoutError_add (eaux a ha)
      obtain ⟨y3, hy3, z3, hz3, e3⟩ := Zonotope.exists_withoutError_add hτ
      have hy := Interval.plus_outer _ _ (Set.add_mem_add (Interval.plus_outer _ _
        (Set.add_mem_add hy1 hy2)) hy3)
      have hz := Interval.plus_outer _ _ (Set.add_mem_add (Interval.plus_outer _ _
        (Set.add_mem_add hz1 hz2)) hz3)
      have hB := Interval.add_mem_zonotopeWithError (aux_mem_shift hy st.trans.c) hz
      have e4 : d + τ - c + (exp (((k + 1 : ℕ) * r) • A) *ᵥ a + b)
          = y1 + y2 + y3 - c + (z1 + z2 + z3) := by
        rw [e2, show d + τ - c + (y2 + z2 + b) = (d + b) + (y2 + z2) + τ - c by abel, e1, e3]
        abel
      rw [e4]
      exact hB
    -- the rest of the constant part, mapped for the next step
    · have h0 := aux_mem_centered hτ
      have h := Zonotope.add_mem_plus (Zonotope.mtimesNear_outer e hE h0) hcm
      rwa [add_comm] at h
    · rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_add]
      have : exp (r • A) *ᵥ d = d + τ - Real.MatExp.expIntegral A r *ᵥ u₀ := by rw [← hdτ]; abel
      rw [this]; abel

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
