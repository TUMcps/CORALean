module

public import CORALean.ContDynamics.LinearSysDT.Operations.SimulateFloat
public import CORALean.ContSet.Interval.Float.Theorems.Basic
public import CORALean.ContSet.Interval.Float.Theorems.MatMulOuter
public import CORALean.ContSet.Interval.Float.Theorems.MatPlusOuter
public import CORALean.ContSet.Interval.Float.Theorems.MatPowOuter
public import CORALean.ContSet.Interval.Float.Theorems.MemPoint
public import CORALean.ContSet.Interval.Float.Theorems.MtimesMem
public import CORALean.ContSet.Interval.Float.Theorems.PlusOuter

@[expose] public section

/-!
# A run of the whole equation lies in the boxes of `simulateFloat`

The states and outputs of the real run from the stored state under the stored signals, by induction
on the step. An outer statement.

## Inputs
* `sys` – system
* `x₀` – initial state
* `u` – input signal
* `w` – disturbance signal
* `v` – noise signal
* `x` – states of the run
* `y` – outputs of the run
* `k` – step

## Hypotheses
* `h₀` – run starts at `x₀`
* `hstep` – states follow the equation
* `hout` – outputs follow the equation

## Conclusion
* state and output lie in their boxes
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Matrix CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- `((M X + N u) + c) + L w` holds the exact value at a point of `X`. -/
private theorem LinearSysDT.aux_affine_mem {m r p : ℕ} (M : Mat 𝕋 p n)
    (N : Mat 𝕋 p m) (c : Vec 𝕋 p) (L : Mat 𝕋 p r) {X : Interval (Vec 𝕋 n)} (u : Vec 𝕋 m)
    (w : Vec 𝕋 r) {x : Vec ℝ n} (hx : x ∈ X.toSet) : -- --- CONCL ---
    toRealMat M *ᵥ x + toRealMat N *ᵥ toRealVec u + toRealVec c + toRealMat L *ᵥ toRealVec w
      ∈ ((((Interval.mtimes M X).plus (Interval.mtimes N (Interval.point u))).plus
        (Interval.point c)).plus
        (Interval.mtimes L (Interval.point w))).materialise.toSet := by -- --- PROOF ---
  rw [Interval.materialise_eq]
  exact Interval.plus_outer _ _ ⟨_, Interval.plus_outer _ _ ⟨_, Interval.plus_outer _ _
    ⟨_, Interval.mtimes_mem M _ rfl X hx, _, Interval.mtimes_mem N _ rfl _ (Interval.mem_point u),
      rfl⟩, _, Interval.mem_point c, rfl⟩, _,
    Interval.mtimes_mem L _ rfl _ (Interval.mem_point w), rfl⟩


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearSysDT.mem_simulateFloat (sys : LinearSysDT 𝕋 n) (x₀ : Vec 𝕋 n)
    (u : ℕ → Vec 𝕋 sys.m) (w : ℕ → Vec 𝕋 sys.r) (v : ℕ → Vec 𝕋 sys.s) {x : ℕ → Vec ℝ n}
    {y : ℕ → Vec ℝ sys.q} (h₀ : x 0 = toRealVec x₀)
    (hstep : ∀ k, x (k + 1) = toRealMat sys.A *ᵥ x k + toRealMat sys.B *ᵥ toRealVec (u k)
      + toRealVec sys.c + toRealMat sys.E *ᵥ toRealVec (w k))
    (hout : ∀ k, y k = toRealMat sys.C *ᵥ x k + toRealMat sys.D *ᵥ toRealVec (u k)
      + toRealVec sys.k + toRealMat sys.F *ᵥ toRealVec (v k)) (k : ℕ) : -- --- CONCL ---
    x k ∈ (sys.simulateFloat x₀ u w v k).1.toSet
      ∧ y k ∈ (sys.simulateFloat x₀ u w v k).2.toSet := by -- --- PROOF ---
  -- the states, by induction on the step
  have hx : x k ∈ (sys.step_statesFloat x₀ u w k).toSet := by
    induction k with
    | zero => rw [h₀]; exact Interval.mem_point x₀
    | succ k ih => rw [hstep]; exact LinearSysDT.aux_affine_mem _ _ _ _ _ _ ih
  exact ⟨hx, by rw [hout]; exact LinearSysDT.aux_affine_mem _ _ _ _ _ _ hx⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
