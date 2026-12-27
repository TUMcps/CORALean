module

public import CORALean.ContDynamics.NonlinearSys.Operations.DynModelFloat
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprEncloseRowsFloatEq
public import CORALean.ContSet.Interval.Float.Theorems.Basic

@[expose] public section

/-!
# What the check of the model of trees accepts

`dynModelFloat` holds on the boxes on which every tree of the field and of its first and second
derivatives passes the check of smoothness; the second derivatives are those by the lower variable
first.

## Inputs
* `p` – the order of the elementary functions' series
* `f` – the trees of the field
* `X` – box of the states
* `U` – box of the inputs

## Hypotheses
* `hD` – the model holds on the boxes

## Conclusion
* every tree passes the check
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

/-- What `dom` accepts: every tree of the field and of its first and second derivatives passes the
check on the box. -/
theorem NonlinearSys.dynModelFloat_dom {p : ℕ} {f : Fin n → DynExpr 𝕋} {X : Interval (Vec 𝕋 n)}
    {U : Interval (Vec 𝕋 m)}
    (hD : (NonlinearSys.dynModelFloat p n m f).dom X U = true) : -- --- CONCL ---
    (∀ i, (f i).isRegularCheck p X U = true)
      ∧ (∀ i (a : Fin (n + m)), ((f i).diff n a).isRegularCheck p X U = true)
      ∧ ∀ i (a b : Fin (n + m)), (((f i).diff n ↑(min a b)).diff n
        ↑(max a b)).isRegularCheck p X U = true := by -- --- PROOF ---
  simp only [NonlinearSys.dynModelFloat, DynExpr.encloseRowsFloat_eq,
    Interval.materialise_eq, Bool.and_eq_true,
    Array.all_eq_true', Array.mem_ofFn, Array.mem_map, forall_exists_index,
    forall_apply_eq_imp_iff, and_imp] at hD
  refine ⟨hD.1.1, hD.1.2, fun i a b => ?_⟩
  simpa [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, (min a b).isLt] using hD.2 i a b


end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
