module

public import CORALean.ContDynamics.NonlinearSys.Operations.DynModelFloat
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprEncloseFloatMemOfIsInDomain
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprEncloseRowsFloatEq
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprEvalDiffDiffComm
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprIsRegularCheckSound
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynModelFloatDom
public import CORALean.ContSet.Interval.Float.Theorems.Basic

@[expose] public section

/-!
# The boxes of the model of trees hold the trees' values

On boxes the model `dynModelFloat` holds on, its field box holds the values of the trees, its
Jacobian boxes those of the first derivatives and its Hessian boxes those of the second, in any
order of the two variables. The points may differ from row to row, as the mean value theorem gives
them.

## Inputs
* `p` – the order of the elementary functions' series
* `f` – the trees of the field
* `X` – box of the states
* `U` – box of the inputs
* `xs` – a state per row
* `us` – an input per row

## Hypotheses
* `hD` – the model holds on the boxes
* `hx` – the states lie in their box
* `hu` – the inputs lie in their box

## Conclusion
* the four memberships
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The `i`-th box of a row of boxes built by `Array.ofFn`. -/
private theorem aux_getD_ofFn {α : Type} {k : ℕ} (g : Fin k → α) (d : α) (i : Fin k) :
    (Array.ofFn g).getD i d = g i := by
  simp [Array.getD_eq_getD_getElem?]

/-- A tree's value at a point of a box it passes the check on lies between the ends of its
range. -/
private theorem aux_mem {p : ℕ} {e : DynExpr 𝕋} {X : Interval (Vec 𝕋 n)}
    {U : Interval (Vec 𝕋 m)} (he : e.isRegularCheck p X U = true) {x : Vec ℝ n} {u : Vec ℝ m}
    (hx : x ∈ X.toSet) (hu : u ∈ U.toSet) :
    toReal ((e.encloseFloat p X U).inf 0) ≤ e.eval x u
      ∧ e.eval x u ≤ toReal ((e.encloseFloat p X U).sup 0) :=
  DynExpr.encloseFloat_mem_of_isInDomain (DynExpr.isRegularCheck_sound he).1 hx hu 0

/-- The field box holds the trees' values. -/
private theorem aux_f_mem {p : ℕ} {f : Fin n → DynExpr 𝕋}
    {X : Interval (Vec 𝕋 n)} {U : Interval (Vec 𝕋 m)}
    (hD : (NonlinearSys.dynModelFloat p n m f).dom X U = true) {xs : Fin n → Vec ℝ n}
    {us : Fin n → Vec ℝ m} (hx : ∀ i, xs i ∈ X.toSet) (hu : ∀ i, us i ∈ U.toSet) : -- --- CONCL ---
    (fun i => (f i).eval (xs i) (us i))
      ∈ ((NonlinearSys.dynModelFloat p n m f).f X U).toSet := by -- --- PROOF ---
  intro i
  set M := NonlinearSys.dynModelFloat p n m f with hM
  show toReal ((M.f X U).inf i) ≤ (f i).eval (xs i) (us i)
    ∧ (f i).eval (xs i) (us i) ≤ toReal ((M.f X U).sup i)
  simpa [hM, NonlinearSys.dynModelFloat, DynExpr.encloseRowsFloat_eq,
    Interval.materialise_eq, aux_getD_ofFn] using
    aux_mem ((NonlinearSys.dynModelFloat_dom hD).1 i) (hx i) (hu i)

/-- The state Jacobian box holds, in row `i`, the first derivatives at a point `(xs i, us i)` of
the boxes. -/
private theorem aux_jacX_mem {p : ℕ} {f : Fin n → DynExpr 𝕋}
    {X : Interval (Vec 𝕋 n)} {U : Interval (Vec 𝕋 m)}
    (hD : (NonlinearSys.dynModelFloat p n m f).dom X U = true) {xs : Fin n → Vec ℝ n}
    {us : Fin n → Vec ℝ m} (hx : ∀ i, xs i ∈ X.toSet) (hu : ∀ i, us i ∈ U.toSet) : -- --- CONCL ---
    (fun i j => ((f i).diff n j).eval (xs i) (us i) : Mat ℝ n n)
      ∈ ((NonlinearSys.dynModelFloat p n m f).jacX X U).toSet := by -- --- PROOF ---
  rintro ⟨i, j⟩
  set M := NonlinearSys.dynModelFloat p n m f with hM
  set e := (f i).diff n j
  show toReal ((M.jacX X U).inf i j) ≤ e.eval (xs i) (us i)
    ∧ e.eval (xs i) (us i) ≤ toReal ((M.jacX X U).sup i j)
  have hj : (j : ℕ) < n + m := by omega
  simpa [hM, e, NonlinearSys.dynModelFloat, DynExpr.encloseRowsFloat_eq,
    Interval.materialise_eq, aux_getD_ofFn,
    Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hj] using
    aux_mem ((NonlinearSys.dynModelFloat_dom hD).2.1 i (Fin.castAdd m j)) (hx i) (hu i)

/-- The input Jacobian box holds, in row `i`, the first derivatives by the inputs at a point
`(xs i, us i)` of the boxes. -/
private theorem aux_jacU_mem {p : ℕ} {f : Fin n → DynExpr 𝕋}
    {X : Interval (Vec 𝕋 n)} {U : Interval (Vec 𝕋 m)}
    (hD : (NonlinearSys.dynModelFloat p n m f).dom X U = true) {xs : Fin n → Vec ℝ n}
    {us : Fin n → Vec ℝ m} (hx : ∀ i, xs i ∈ X.toSet) (hu : ∀ i, us i ∈ U.toSet) : -- --- CONCL ---
    (fun i j => ((f i).diff n (n + j)).eval (xs i) (us i) : Mat ℝ n m)
      ∈ ((NonlinearSys.dynModelFloat p n m f).jacU X U).toSet := by -- --- PROOF ---
  rintro ⟨i, j⟩
  set M := NonlinearSys.dynModelFloat p n m f with hM
  set e := (f i).diff n (n + j)
  show toReal ((M.jacU X U).inf i j) ≤ e.eval (xs i) (us i)
    ∧ e.eval (xs i) (us i) ≤ toReal ((M.jacU X U).sup i j)
  simpa [hM, e, NonlinearSys.dynModelFloat, DynExpr.encloseRowsFloat_eq,
    Interval.materialise_eq, aux_getD_ofFn,
    Array.getD_eq_getD_getElem?] using
    aux_mem ((NonlinearSys.dynModelFloat_dom hD).2.1 i (Fin.natAdd n j)) (hx i) (hu i)

/-- The Hessian box of component `i` holds its second derivatives at a point of the boxes. -/
private theorem aux_hess_mem {p : ℕ} {f : Fin n → DynExpr 𝕋}
    {X : Interval (Vec 𝕋 n)} {U : Interval (Vec 𝕋 m)}
    (hD : (NonlinearSys.dynModelFloat p n m f).dom X U = true) {x : Vec ℝ n} {u : Vec ℝ m}
    (hx : x ∈ X.toSet) (hu : u ∈ U.toSet) (i : Fin n) : -- --- CONCL ---
    (fun a b => (((f i).diff n a).diff n b).eval x u : Mat ℝ (n + m) (n + m))
      ∈ ((NonlinearSys.dynModelFloat p n m f).hess X U i).toSet := by -- --- PROOF ---
  rintro ⟨a, b⟩
  set M := NonlinearSys.dynModelFloat p n m f with hM
  -- the entry's tree, and the second derivative it stands for, by the symmetry of the Hessian
  set e := ((f i).diff n ↑(min a b)).diff n ↑(max a b) with he
  have hsymm : (((f i).diff n a).diff n b).eval x u = e.eval x u := by
    rcases le_total a b with h | h
    · rw [he, min_eq_left h, max_eq_right h]
    · rw [he, min_eq_right h, max_eq_left h]
      have hreg : ∀ {e : DynExpr 𝕋}, e.isRegularCheck p X U = true → e.IsRegularAt x u :=
        fun h => (DynExpr.isRegularCheck_sound h).2 _ hx _ hu
      exact DynExpr.eval_diff_diff_comm (hreg ((NonlinearSys.dynModelFloat_dom hD).1 i))
        fun v => hreg ((NonlinearSys.dynModelFloat_dom hD).2.1 i v)
  show toReal ((M.hess X U i).inf a b) ≤ (((f i).diff n a).diff n b).eval x u
    ∧ (((f i).diff n a).diff n b).eval x u ≤ toReal ((M.hess X U i).sup a b)
  rw [hsymm]
  show toReal ((M.hess X U i).inf a b) ≤ e.eval x u ∧ e.eval x u ≤ toReal ((M.hess X U i).sup a b)
  simpa [hM, e, NonlinearSys.dynModelFloat, DynExpr.encloseRowsFloat_eq,
    Interval.materialise_eq, aux_getD_ofFn,
    Array.getD_eq_getD_getElem?] using
    aux_mem ((NonlinearSys.dynModelFloat_dom hD).2.2 i a b) hx hu


-- =======================================  MAIN THEOREM  ======================================= --

theorem NonlinearSys.dynModelFloat_deriv_mem {p : ℕ} {f : Fin n → DynExpr 𝕋}
    {X : Interval (Vec 𝕋 n)} {U : Interval (Vec 𝕋 m)}
    (hD : (NonlinearSys.dynModelFloat p n m f).dom X U = true) {xs : Fin n → Vec ℝ n}
    {us : Fin n → Vec ℝ m} (hx : ∀ i, xs i ∈ X.toSet) (hu : ∀ i, us i ∈ U.toSet) :
    (fun i => (f i).eval (xs i) (us i)) ∈ ((NonlinearSys.dynModelFloat p n m f).f X U).toSet
      ∧ (fun i j => ((f i).diff n j).eval (xs i) (us i) : Mat ℝ n n)
        ∈ ((NonlinearSys.dynModelFloat p n m f).jacX X U).toSet
      ∧ (fun i j => ((f i).diff n (n + j)).eval (xs i) (us i) : Mat ℝ n m)
        ∈ ((NonlinearSys.dynModelFloat p n m f).jacU X U).toSet
      ∧ ∀ i, (fun a b => (((f i).diff n a).diff n b).eval (xs i) (us i) : Mat ℝ (n + m) (n + m))
        ∈ ((NonlinearSys.dynModelFloat p n m f).hess X U i).toSet :=
  ⟨aux_f_mem hD hx hu, aux_jacX_mem hD hx hu, aux_jacU_mem hD hx hu,
    fun i => aux_hess_mem hD (hx i) (hu i) i⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
