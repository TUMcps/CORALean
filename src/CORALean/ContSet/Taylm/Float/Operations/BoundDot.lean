module

public import CORALean.ContSet.Taylm.Float.Operations.Basic
public import CORALean.ContSet.Taylm.Float.Operations.BoundsMono
public import CORALean.ContSet.Taylm.Float.Theorems.BoundsMonoMem
public import CORALean.ContSet.Taylm.Float.Theorems.SmulOuter
public import CORALean.ContSet.Taylm.Float.Theorems.SumMergedOuter
public import CORALean.ContSet.Taylm.Real.Theorems.MemToSetIff
public import CORALean.Global.Float.FloatBound

@[expose] public section

/-!
# `Taylm.boundDot` over a floating-point scalar

CORA's `@taylm/supportFunc_` at `upper`: the float upper end of the range of `dirᵀ T`. The models
scaled by the entries of the direction are added by `Taylm.sumMerged`, which merges equal monomials
as CORA does, so that terms can cancel; the range of the sum is `Taylm.boundsMono`. The direction is
a float vector `a` and `hc` says the functional `c` reads it, as for `Interval.boundDot`. An upper
bound only.

## Inputs
* `c` – direction as a linear functional
* `a` – float direction
* `T` – family of Taylor models

## Hypotheses
* `hc` – float direction represents the functional

## Output
* float upper bound of the functional over the models
-/

-- Authors:       Claude Sonnet 5.5
-- Written:       02-October-2026
-- Last update:   14-October-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `supportFunc_`, `upper`: the upper end of the range of `aᵀ T`, rounded up. -/
def Taylm.boundDot {c : Vec ℝ m →ₗ[ℝ] ℝ} (a : Vec 𝕋 m) (T : Fin m → Taylm 𝕋 n)
    (hc : ∀ x : Vec ℝ m, c x = ∑ j, toReal (a j) * x j) :
    FloatBound 𝕋 (Taylm.toSet T) c where
  val := match m, a, T with
    | 0, _, _ => zero
    | _ + 1, a, T => (Taylm.sumMerged fun j => (T j).smul (a j) (a j)).boundsMono.sup
  le x hx := by
    -- the point is the value at some `t` of functions the models enclose
    obtain ⟨f, hf, t, ht, hxf⟩ := (Real.Taylm.mem_toSet_iff _ x).1 hx
    rw [hc x]
    cases m with
    | zero => simp [toReal_zero]
    | succ m =>
      have hsum := Taylm.sumMerged_outer
        (T := fun j => (T j).smul (a j) (a j)) (f := fun j t => toReal (a j) * f j t)
        fun j => Taylm.smul_outer ⟨le_refl _, le_refl _⟩ (hf j)
      have hmem := Taylm.boundsMono_mem hsum ht
      simpa [hxf] using hmem.2

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
