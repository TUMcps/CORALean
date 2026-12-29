module

public import CORALean.ContDynamics.LinearSysDT.Operations.FalsifyExact
public import CORALean.Global.LinProg.Certify.Theorems.RefutesBoxSound

@[expose] public section

/-!
# A falsified run of a linear discrete-time system violates the specification

The run from `x₀` under the inputs, without disturbance and noise, has its output at step `k` in the
unsafe set or out of the safe one.

## Inputs
* `sys` – system
* `H` – the rows of the specification's set
* `isUnsafe` – whether the set is to be avoided, else it is the safe one
* `x₀` – start state
* `u` – input of every step
* `k` – the step
* `x` – states of the run
* `y` – outputs of the run

## Hypotheses
* `h` – the certificate holds
* `h₀` – the run starts in `x₀`
* `hx` – its steps are those of the system
* `hy` – its outputs are those of the system

## Conclusion
* the output at step `k` violates the specification
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Matrix CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The exact value is that over the reals. -/
private theorem aux_affine {d m : ℕ} (M : Mat 𝕋 d n) (N : Mat 𝕋 d m) (c : Vec 𝕋 d)
    (x : Vector ℚ n) (u : Vec 𝕋 m) (i : Fin d) : -- --- CONCL ---
    (((LinearSysDT.step_affine M N c x u)[i] : ℚ) : ℝ) =
      (toRealMat M *ᵥ (fun j => ((x[j] : ℚ) : ℝ)) + toRealMat N *ᵥ toRealVec u +
        toRealVec c) i := by -- --- PROOF ---
  simp [LinearSysDT.step_affine, Matrix.mulVec, dotProduct, toRealMat, toRealVec,
    ToRat.toReal_toRat]


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearSysDT.falsifyExact_sound {sys : LinearSysDT 𝕋 n} {H : HalfspaceRows 𝕋}
    {isUnsafe : Bool} {x₀ : Vec 𝕋 n} {u : ℕ → Vec 𝕋 sys.m} {k : ℕ}
    (h : sys.falsifyExact H isUnsafe x₀ u k = true) {x : ℕ → Vec ℝ n} {y : ℕ → Vec ℝ sys.q}
    (h₀ : x 0 = toRealVec x₀)
    (hx : ∀ k, x (k + 1) = toRealMat sys.A *ᵥ x k + toRealMat sys.B *ᵥ toRealVec (u k) +
      toRealVec sys.c)
    (hy : ∀ k, y k = toRealMat sys.C *ᵥ x k + toRealMat sys.D *ᵥ toRealVec (u k) +
      toRealVec sys.k) : -- --- CONCL ---
    if isUnsafe then y k ∈ H.toSet sys.q else y k ∉ H.toSet sys.q := by -- --- PROOF ---
  -- the exact states are those of the run
  have hs : ∀ k, (fun j => (((sys.step_exactState x₀ u k)[j] : ℚ) : ℝ)) = x k := by
    intro k
    induction k with
    | zero =>
      funext j
      simp [LinearSysDT.step_exactState, h₀, toRealVec, ToRat.toReal_toRat]
    | succ k ih =>
      funext j
      rw [hx k, ← ih]
      exact aux_affine _ _ _ _ _ j
  refine HalfspaceRows.refutesBox_sound h fun i => ?_
  have hi := aux_affine sys.C sys.D sys.k (sys.step_exactState x₀ u k) (u k) i
  rw [hs k, ← hy k] at hi
  exact ⟨hi.le, hi.ge⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
