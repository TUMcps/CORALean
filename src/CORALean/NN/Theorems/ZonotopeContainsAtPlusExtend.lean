module

public import CORALean.ContSet.Zonotope.Float.Theorems.ContainsAtMtimes
public import CORALean.ContSet.Zonotope.Float.Theorems.ContainsAtPlus
public import CORALean.ContSet.Zonotope.Float.Theorems.MemToSetIffContainsAt
public import CORALean.ContSet.Zonotope.Float.Theorems.MemGeneratorError
public import CORALean.ContSet.Zonotope.Float.Theorems.Basic
public import CORALean.ContSet.Interval.Float.Theorems.Basic
public import CORALean.ContSet.Interval.Float.Theorems.PlusOuter
public import CORALean.ContSet.Interval.Float.Theorems.SubMemResidual
public import CORALean.ContSet.Conversion.Float.Theorems.ZonotopeIntervalContains
public import CORALean.ContSet.Conversion.Float.Theorems.IntervalZonotopeContains

@[expose] public section

/-!
# The sum with a zonotope of new factors

## Inputs
* `Z₁` – a zonotope
* `Z₂` – a zonotope at new factors
* `β` – weights, the first ones those of `Z₁`
* `γ` – the weights of `Z₂`
* `x₁` – a point of `Z₁`
* `x₂` – a point of `Z₂`

## Hypotheses
* `hβ` – the weights lie in `[-1, 1]`
* `h₁` – `Z₁` holds `x₁` at `β`
* `h₂` – `Z₂` holds `x₂` at `γ`

## Conclusion
* the sum holds `x₁ + x₂` at weights that are `β` on the generators of `Z₁`
-/

-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Zonotope.containsAt_plus_extend {Z₁ Z₂ : Zonotope (Vec 𝕋 n)} {β : ℕ → ℝ} {γ : Vec ℝ Z₂.h}
    {x₁ x₂ : Vec ℝ n} (hβ : ∀ j, |β j| ≤ 1) (h₁ : Z₁.ContainsAt (fun j => β j.1) x₁)
    (h₂ : Z₂.ContainsAt γ x₂) : -- --- CONCL ---
    ∃ β' : ℕ → ℝ, (∀ j, |β' j| ≤ 1) ∧ (∀ j < Z₁.h, β' j = β j) ∧
      (Z₁.plus Z₂).ContainsAt (fun j => β' j.1) (x₁ + x₂) := by -- --- PROOF ---
  let β' : ℕ → ℝ := fun j =>
    if j < Z₁.h then β j else if hj : j - Z₁.h < Z₂.h then γ ⟨j - Z₁.h, hj⟩ else 0
  refine ⟨β', fun j => ?_, fun j hj => if_pos hj, ?_⟩
  · simp only [β']
    split_ifs
    · exact hβ j
    · exact h₂.1 _
    · simp
  · have key := Zonotope.containsAt_plus h₁ h₂
    have e : Fin.append (fun j : Fin Z₁.h => β j.1) γ = fun j : Fin (Z₁.h + Z₂.h) => β' j.1 := by
      funext j
      refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j
      · simp [β', j'.2]
      · simp [β']
    convert key using 2
    exact (congrFun e _).symm

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
