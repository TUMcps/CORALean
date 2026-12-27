module

public import CORALean.ContSet.Capsule.Float.Operations.BoundDotUp

@[expose] public section

/-!
# `Capsule.boundDotUp` bounds the capsule

The bound with the length of the direction computed (`normUp`) holds on every point of the capsule:
the statement that the `FloatBound` carries, by name. CORA.cpp's `Capsule::support_function` is this
bound at round-to-nearest.

## Inputs
* `C` – capsule
* `f` – linear functional
* `a` – float direction vector
* `p` – Newton steps for the norm

## Hypotheses
* `hf` – `a` represents `f`

## Conclusion
* `f` on the capsule is at most the float bound
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Capsule.boundDotUp_le (C : Capsule 𝕋 n) {f : Vec ℝ n →ₗ[ℝ] ℝ} (a : Vec 𝕋 n)
    (hf : ∀ x : Vec ℝ n, f x = ∑ i, toReal (a i) * x i) (p : ℕ) :
    ∀ x ∈ C.toSet, f x ≤ toReal (C.boundDotUp a hf p).val :=
  (C.boundDotUp a hf p).le

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
