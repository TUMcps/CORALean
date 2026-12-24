module

public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprEncloseRowsFloatEq
public import CORALean.ContDynamics.NonlinearSys.Operations.DynModelFloat
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprDiffHasDerivAt
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprEvalDiffDiffComm
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprIsRegularAtContDiffAt
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprIsRegularCheckSound
public import CORALean.ContSet.Interval.Float.Theorems.Basic
public import CORALean.ContSet.Interval.Float.Theorems.IsCompact
public import CORALean.ContSet.Interval.Float.Theorems.MemPoint
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Normed.Module.Convex

@[expose] public section

/-!
# The oracle's model of a dynamics tree encloses the real field

The model the oracle builds from the request's trees (`dynModelFloat`) encloses, to second order,
the system whose field is the trees' real value (`DynExpr.eval`), for every tree: the model's own
check `dom` accepts a box only where the trees and their derivatives are smooth and enclosed
(`isRegularCheck_sound`). On a segment of such a box each component has the derivative its symbolic
derivatives give (`hasDerivAt_eval_line`), and so has that derivative: the mean value theorem gives
the slope, Rolle's theorem twice the expansion. Around the box the field is `C¹`, the smooth points
being open, so it is Lipschitz a little beyond it. This discharges the float reach theorems'
hypothesis.

## Inputs
* `p` – the tuning of the elementary functions
* `f` – the tree of each component
* `sys` – the system

## Hypotheses
* `hsys` – the system's field is the trees' value

## Conclusion
* the model encloses the system
-/

-- Authors:       Claude Opus 5.5
-- Written:       21-December-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float SoundFloatArithmetic Matrix

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

omit [ToRat 𝕋] in
/-- A box holds the segment from one of its points to another. -/
private theorem aux_segment_mem {k : ℕ} {I : Interval (Vec 𝕋 k)} {y y' : Vec ℝ k}
    (hy : y ∈ I.toSet) (hy' : y' ∈ I.toSet) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : -- --- CONCL ---
    y' + s • (y - y') ∈ I.toSet := by -- --- PROOF ---
  intro i
  have h1 : toReal (I.inf i) ≤ (y i : ℝ) := (hy i).1
  have h2 : (y i : ℝ) ≤ toReal (I.sup i) := (hy i).2
  have h3 : toReal (I.inf i) ≤ (y' i : ℝ) := (hy' i).1
  have h4 : (y' i : ℝ) ≤ toReal (I.sup i) := (hy' i).2
  obtain ⟨hs0, hs1⟩ := hs
  show toReal (I.inf i) ≤ (y' i : ℝ) + s * ((y i : ℝ) - y' i)
    ∧ (y' i : ℝ) + s * ((y i : ℝ) - y' i) ≤ toReal (I.sup i)
  constructor <;> nlinarith

/-- The second-order expansion on `[0, 1]` with a Lagrange remainder, by Rolle's theorem twice. -/
private theorem aux_taylor {g G₁ G₂ : ℝ → ℝ} (hg : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (G₁ s) s)
    (hG : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt G₁ (G₂ s) s) : -- --- CONCL ---
    ∃ c ∈ Set.Icc (0 : ℝ) 1, g 1 = g 0 + G₁ 0 + G₂ c / 2 := by -- --- PROOF ---
  set K := g 1 - g 0 - G₁ 0
  -- 1. `φ = g - g 0 - G₁ 0 s - K s²` vanishes at both ends, so `φ'` at some `s₁ ∈ (0, 1)`
  have hφ : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun s => g s - g 0 - G₁ 0 * s - K * s ^ 2)
      (G₁ s - G₁ 0 - K * (2 * s)) s := fun s hs =>
    ((((hg s hs).sub_const (g 0)).sub ((hasDerivAt_id s).const_mul (G₁ 0))).sub
      ((hasDerivAt_pow 2 s).const_mul K)).congr_deriv (by simp)
  obtain ⟨s₁, hs₁, h₁⟩ := exists_hasDerivAt_eq_zero
    (f' := fun s => G₁ s - G₁ 0 - K * (2 * s)) zero_lt_one
    (fun s hs => (hφ s hs).continuousAt.continuousWithinAt) (by simp [K])
    (fun s hs => hφ s (Set.Ioo_subset_Icc_self hs))
  -- 2. `ψ = G₁ - G₁ 0 - 2 K s` vanishes at `0` and `s₁`, so `ψ' = G₂ - 2K` at some `c`
  have hψ : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s => G₁ s - G₁ 0 - K * (2 * s)) (G₂ s - K * 2) s := fun s hs =>
    (((hG s hs).sub_const (G₁ 0)).sub (((hasDerivAt_id s).const_mul 2).const_mul K)).congr_deriv
      (by simp)
  obtain ⟨c, hc, h₂⟩ := exists_hasDerivAt_eq_zero (f' := fun s => G₂ s - K * 2) hs₁.1
    (fun s hs => (hψ s ⟨hs.1, hs.2.trans hs₁.2.le⟩).continuousAt.continuousWithinAt)
    (by simp; linarith) (fun s hs => hψ s ⟨hs.1.le, hs.2.le.trans hs₁.2.le⟩)
  refine ⟨c, ⟨hc.1.le, (hc.2.trans hs₁.2).le⟩, ?_⟩
  linarith

/-- The `i`-th box of a row of boxes built by `Array.ofFn`. -/
private theorem aux_getD_ofFn {α : Type} {k : ℕ} (g : Fin k → α) (d : α) (i : Fin k) :
    (Array.ofFn g).getD i d = g i := by
  simp [Array.getD_eq_getD_getElem?]

/-- What `dom` accepts: every tree of the field and of its first and second derivatives passes the
check on the box. -/
private theorem aux_dom {p : ℕ} {f : Fin n → DynExpr 𝕋} {X : Interval (Vec 𝕋 n)}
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
    (hD : (NonlinearSys.dynModelFloat p n m f).dom X U = true) {x : Vec ℝ n} {u : Vec ℝ m}
    (hx : x ∈ X.toSet) (hu : u ∈ U.toSet) : -- --- CONCL ---
    (fun i => (f i).eval x u)
      ∈ ((NonlinearSys.dynModelFloat p n m f).f X U).toSet := by -- --- PROOF ---
  intro i
  set M := NonlinearSys.dynModelFloat p n m f with hM
  show toReal ((M.f X U).inf i) ≤ (f i).eval x u ∧ (f i).eval x u ≤ toReal ((M.f X U).sup i)
  simpa [hM, NonlinearSys.dynModelFloat, DynExpr.encloseRowsFloat_eq,
    Interval.materialise_eq, aux_getD_ofFn] using
    aux_mem ((aux_dom hD).1 i) hx hu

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
    aux_mem ((aux_dom hD).2.1 i (Fin.castAdd m j)) (hx i) (hu i)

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
    aux_mem ((aux_dom hD).2.1 i (Fin.natAdd n j)) (hx i) (hu i)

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
      exact DynExpr.eval_diff_diff_comm (hreg ((aux_dom hD).1 i))
        fun v => hreg ((aux_dom hD).2.1 i v)
  show toReal ((M.hess X U i).inf a b) ≤ (((f i).diff n a).diff n b).eval x u
    ∧ (((f i).diff n a).diff n b).eval x u ≤ toReal ((M.hess X U i).sup a b)
  rw [hsymm]
  show toReal ((M.hess X U i).inf a b) ≤ e.eval x u ∧ e.eval x u ≤ toReal ((M.hess X U i).sup a b)
  simpa [hM, e, NonlinearSys.dynModelFloat, DynExpr.encloseRowsFloat_eq,
    Interval.materialise_eq, aux_getD_ofFn,
    Array.getD_eq_getD_getElem?] using
    aux_mem ((aux_dom hD).2.2 i a b) hx hu


omit [ToRat 𝕋] in
/-- A field that is `C¹` at every point of a box is Lipschitz in the state a little beyond it: the
points where it is `C¹` are open, so they hold a closed neighborhood of the box, compact and
convex. -/
private theorem aux_lipschitz_near {g : Vec ℝ n × Vec ℝ m → Vec ℝ n} {X : Interval (Vec 𝕋 n)}
    {U : Interval (Vec 𝕋 m)}
    (hg : ∀ x ∈ X.toSet, ∀ u ∈ U.toSet, ContDiffAt ℝ 1 g (x, u)) : -- --- CONCL ---
    ∃ r > 0, ∃ L ≥ 0, ∀ x ∈ Metric.thickening r X.toSet, ∀ x' ∈ Metric.thickening r X.toSet,
      ∀ u ∈ U.toSet, ‖g (x, u) - g (x', u)‖ ≤ L * ‖x - x'‖ := by -- --- PROOF ---
  set K : Set (Vec ℝ n × Vec ℝ m) := X.toSet ×ˢ U.toSet
  have hKc : IsCompact K := X.isCompact_toSet.prod U.isCompact_toSet
  have hKconv : Convex ℝ K := (Interval.convex_toSet X).prod (Interval.convex_toSet U)
  -- the open set of the points where the field is `C¹` holds a closed neighborhood of the box
  have hopen : IsOpen {z | ContDiffAt ℝ 1 g z} :=
    isOpen_iff_mem_nhds.mpr fun z (hz : ContDiffAt ℝ 1 g z) => hz.eventually (by simp)
  obtain ⟨r, hr, hsub⟩ := hKc.exists_cthickening_subset_open hopen fun z hz => hg z.1 hz.1 z.2 hz.2
  obtain ⟨L, hL⟩ := ContDiffOn.exists_lipschitzOnWith (s := Metric.cthickening r K)
    (fun z hz => (show ContDiffAt ℝ 1 g z from hsub hz).contDiffWithinAt) one_ne_zero
    (hKconv.cthickening r) hKc.cthickening
  -- a state near the box, with an input of the box, is in it
  have hmem : ∀ x ∈ Metric.thickening r X.toSet, ∀ u ∈ U.toSet,
      (x, u) ∈ Metric.cthickening r K := by
    intro x hx u hu
    obtain ⟨y, hy, hxy⟩ := Metric.mem_thickening_iff.mp hx
    refine Metric.thickening_subset_cthickening _ _ (Metric.mem_thickening_iff.mpr
      ⟨(y, u), ⟨hy, hu⟩, ?_⟩)
    simpa [Prod.dist_eq] using hxy
  refine ⟨r, hr, L, L.2, fun x hx x' hx' u hu => ?_⟩
  have h := hL.dist_le_mul _ (hmem x hx u hu) _ (hmem x' hx' u hu)
  rw [← dist_eq_norm, ← dist_eq_norm]
  simpa [Prod.dist_eq] using h


-- =======================================  MAIN THEOREM  ======================================= --

theorem NonlinearSys.dynModelFloat_encloses {p : ℕ} {f : Fin n → DynExpr 𝕋}
    {sys : NonlinearSys n m}
    (hsys : ∀ x u, sys.f x u = fun i => (f i).eval x u) : -- --- CONCL ---
    (NonlinearSys.dynModelFloat p n m f).Encloses sys := by -- --- PROOF ---
  -- the trees are smooth at every point of a box the model holds on
  have hreg : ∀ {e : DynExpr 𝕋} {X : Interval (Vec 𝕋 n)} {U : Interval (Vec 𝕋 m)},
      e.isRegularCheck p X U = true → ∀ {x : Vec ℝ n} {u : Vec ℝ m}, x ∈ X.toSet → u ∈ U.toSet →
        e.IsRegularAt x u := fun h _ _ hx hu => (DynExpr.isRegularCheck_sound h).2 _ hx _ hu
  -- a sum over the stacked variables is one over the states and one over the inputs
  have hsplit : ∀ (J : Fin (n + m) → ℝ) (dx : Vec ℝ n) (du : Vec ℝ m),
      ∑ v, J v * Fin.append dx du v
        = ∑ j : Fin n, J (Fin.castAdd m j) * dx j + ∑ j : Fin m, J (Fin.natAdd n j) * du j := by
    intro J dx du
    rw [Fin.sum_univ_add]
    simp
  refine ⟨⟨fun X U hD x hx u hu => ?_, fun X U hD x hx x' hx' u hu u' hu' => ?_,
    fun X U hD => ?_⟩, fun X U xs us hD hDs hxs hus x hx u hu => ?_⟩
  -- 1. the field
  · rw [hsys]
    exact aux_f_mem hD hx hu
  -- 2. the slope: per row the mean value theorem on the segment
  · set dx := x - x'
    set du := u - u'
    have hline : ∀ i, ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt _ _ s := fun i s hs =>
      DynExpr.hasDerivAt_eval_line (dx := dx) (du := du)
        (hreg ((aux_dom hD).1 i) (aux_segment_mem hx hx' hs) (aux_segment_mem hu hu' hs))
    have hrow : ∀ i, ∃ c ∈ Set.Ioo (0 : ℝ) 1, (f i).eval x u - (f i).eval x' u'
        = ∑ v : Fin (n + m), ((f i).diff n v).eval (x' + c • dx) (u' + c • du)
          * Fin.append dx du v := by
      intro i
      obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope
        (fun s => (f i).eval (x' + s • dx) (u' + s • du))
        (fun s => ∑ v : Fin (n + m), ((f i).diff n v).eval (x' + s • dx) (u' + s • du)
          * Fin.append dx du v)
        zero_lt_one (fun s hs => (hline i s hs).continuousAt.continuousWithinAt)
        (fun s hs => hline i s (Set.Ioo_subset_Icc_self hs))
      refine ⟨c, hc, ?_⟩
      rw [hceq]
      simp [dx, du]
    -- the slope's rows: the derivatives at that row's point, inside the boxes
    choose c hc hceq using hrow
    have hcI : ∀ i, c i ∈ Set.Icc (0 : ℝ) 1 := fun i => Set.Ioo_subset_Icc_self (hc i)
    refine ⟨_, aux_jacX_mem hD (fun i => aux_segment_mem hx hx' (hcI i))
      (fun i => aux_segment_mem hu hu' (hcI i)), _, aux_jacU_mem hD
      (fun i => aux_segment_mem hx hx' (hcI i)) (fun i => aux_segment_mem hu hu' (hcI i)), ?_⟩
    rw [hsys, hsys]
    funext i
    rw [Pi.sub_apply, hceq i, hsplit]
    simp [Matrix.mulVec, dotProduct, dx, du]
  -- 3. the Lipschitz bound: the field is `C¹` at every point of the box
  · have hC : ∀ x ∈ X.toSet, ∀ u ∈ U.toSet,
        ContDiffAt ℝ 1 (fun z : Vec ℝ n × Vec ℝ m => sys.f z.1 z.2) (x, u) := by
      intro x hx u hu
      simp only [hsys]
      exact contDiffAt_pi.mpr fun i => (hreg ((aux_dom hD).1 i) hx hu).contDiffAt
    exact aux_lipschitz_near hC
  -- 4. the expansion: per row Rolle's theorem twice on the segment from the point
  · set x₀ := toRealVec xs
    set u₀ := toRealVec us
    set dx := x - x₀
    set du := u - u₀
    have hrow : ∀ i, ∃ c ∈ Set.Icc (0 : ℝ) 1, (f i).eval x u = (f i).eval x₀ u₀
        + ∑ v : Fin (n + m), ((f i).diff n v).eval x₀ u₀ * Fin.append dx du v
        + (∑ v : Fin (n + m), (∑ w : Fin (n + m), (((f i).diff n v).diff n w).eval
            (x₀ + c • dx) (u₀ + c • du) * Fin.append dx du w) * Fin.append dx du v) / 2 := by
      intro i
      have hseg := fun s hs => aux_segment_mem (s := s) hx hxs hs
      have hsegu := fun s hs => aux_segment_mem (s := s) hu hus hs
      obtain ⟨c, hc, h⟩ := aux_taylor (g := fun s => (f i).eval (x₀ + s • dx) (u₀ + s • du))
        (fun s hs => DynExpr.hasDerivAt_eval_line
          (hreg ((aux_dom hD).1 i) (hseg s hs) (hsegu s hs)))
        (fun s hs => HasDerivAt.fun_sum fun v _ => ((DynExpr.hasDerivAt_eval_line
          (hreg ((aux_dom hD).2.1 i v) (hseg s hs) (hsegu s hs))).mul_const _))
      refine ⟨c, hc, ?_⟩
      simpa [dx, du] using h
    -- the Jacobian at the point, the Hessian at each row's point of the segment
    choose c hc hceq using hrow
    have hp : x₀ ∈ (Interval.point xs).toSet := Interval.mem_point (α := Vec 𝕋 n) xs
    have hq : u₀ ∈ (Interval.point us).toSet := Interval.mem_point (α := Vec 𝕋 m) us
    refine ⟨_, aux_jacX_mem (xs := fun _ => x₀) (us := fun _ => u₀) hDs (fun _ => hp)
      (fun _ => hq), _, aux_jacU_mem (xs := fun _ => x₀) (us := fun _ => u₀) hDs
      (fun _ => hp) (fun _ => hq), _, fun i => aux_hess_mem hD
      (aux_segment_mem hx hxs (hc i)) (aux_segment_mem hu hus (hc i)) i, ?_⟩
    rw [hsys, hsys]
    funext i
    rw [Pi.sub_apply, hceq i, hsplit]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.val_castAdd, Fin.val_natAdd]
    simp only [dx, du, mul_comm (Fin.append _ _ _)]
    ring

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
