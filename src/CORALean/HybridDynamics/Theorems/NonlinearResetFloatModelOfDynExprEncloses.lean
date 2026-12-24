module

public import CORALean.ContDynamics.NonlinearSys.Definitions.DynExprIsInDomain
public import CORALean.ContDynamics.NonlinearSys.Operations.DynExprIsTotal
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprEncloseFloatMemOfIsInDomain
public import CORALean.HybridDynamics.Definitions.NonlinearResetOfDynExpr
public import CORALean.HybridDynamics.Operations.NonlinearResetFloatModelOfDynExpr

@[expose] public section

/-!
# The boxes of total trees are an interval extension of their reset

Each tree is within its domain over any boxes (`DynExpr.isTotal`), so its box holds
its value (`DynExpr.encloseFloat_mem_of_isInDomain`). With this the enclosure theorems of `lift`,
`synchronize` and `resolve` hold for resets a request gives as trees.

## Inputs
* `p` – tuning of the interval functions
* `f` – trees of the coordinates

## Hypotheses
* `h` – every tree is total

## Conclusion
* float model encloses the reset of the trees
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m q : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A total tree is within its domain on every box. -/
private theorem DynExpr.aux_isInDomain_of_isTotal {e : DynExpr 𝕋} (h : e.isTotal = true) (p : ℕ)
    (X : Float.Interval (Vec 𝕋 n)) (U : Float.Interval (Vec 𝕋 m)) : -- --- CONCL ---
    e.IsInDomain p X U := by -- --- PROOF ---
  induction e with
  | zero | one | const _ | x _ | u _ => trivial
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb =>
    rw [DynExpr.isTotal, Bool.and_eq_true] at h
    exact ⟨iha h.1, ihb h.2⟩
  | neg a iha | sin a iha | cos a iha | sqrt a iha | atan a iha => exact iha h
  | exp a iha =>
    rw [DynExpr.isTotal, Bool.and_eq_true] at h
    exact ⟨h.1, iha h.2⟩
  | log a iha | tan a iha => exact absurd h (by simp [DynExpr.isTotal])
  | pow a k iha =>
    rw [DynExpr.isTotal, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨iha h.1, Or.inl h.2⟩
  | div a b iha _ =>
    cases b with
    | const c =>
      rw [DynExpr.isTotal, Bool.and_eq_true, Bool.or_eq_true] at h
      exact ⟨iha h.1, trivial, fun _ => h.2⟩
    | _ => exact absurd h (by simp [DynExpr.isTotal])


-- =======================================  MAIN THEOREM  ======================================= --

theorem NonlinearReset.FloatModel.ofDynExpr_encloses (p : ℕ) {f : Fin q → DynExpr 𝕋}
    (h : ∀ i, (f i).isTotal = true) :
    (NonlinearReset.FloatModel.ofDynExpr p f : NonlinearReset.FloatModel 𝕋 n m q).Encloses
      (NonlinearReset.ofDynExpr f) where
  f_mem X U _ hx _ hu i :=
    DynExpr.encloseFloat_mem_of_isInDomain (DynExpr.aux_isInDomain_of_isTotal (h i) p X U) hx hu 0

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
