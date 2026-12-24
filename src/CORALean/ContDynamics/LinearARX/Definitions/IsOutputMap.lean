module

public import CORALean.ContDynamics.LinearARX.LinearARX
public import CORALean.Global.Float.SoundFloatArithmetic

@[expose] public section

/-!
# Matrices that give an output of every run

`y(k) = C [y(0); …; y(p-1)] + Σ_(j<K) D_j u(j)` for every run of the ARX model and every input
signal.

## Inputs
* `sys` – ARX system
* `K` – number of inputs
* `k` – time point
* `C` – matrix of the first outputs
* `D` – matrices of the inputs

## Output
* the two sides agree for all initial outputs and inputs
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Matrix CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {q m p : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The matrices `C` and `D` give the output `y(k)` of every run of the model. -/
def LinearARX.IsOutputMap (sys : LinearARX 𝕋 q m p) (K k : ℕ) (C : Mat ℝ q (p * q))
    (D : ℕ → Mat ℝ q m) : Prop :=
  ∀ (y : ℕ → Vec ℝ q) (u : ℕ → Vec ℝ m),
    (∀ k, p ≤ k → y k = ∑ i : Fin p, toRealMat (sys.Abar i) *ᵥ y (k - (i + 1))
      + ∑ j : Fin (p + 1), toRealMat (sys.Bbar j) *ᵥ u (k - j)) →
    y k = C *ᵥ LinearARX.stack p y 0 + ∑ j ∈ Finset.range K, D j *ᵥ u j

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
