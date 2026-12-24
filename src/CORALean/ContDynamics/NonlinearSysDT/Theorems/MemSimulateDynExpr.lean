module

public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprEncloseFloatMemOfIsInDomain
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprIsRegularCheckSound
public import CORALean.ContDynamics.NonlinearSysDT.Operations.SimulateDynExpr
public import CORALean.ContSet.Interval.Float.Theorems.Basic
public import CORALean.ContSet.Interval.Float.Theorems.MemPoint

@[expose] public section

/-!
# A run of the trees lies in the boxes of `simulateDynExpr`

When the run of the boxes succeeds, it has a box for every time point, and the states and outputs
of the real run lie in them. An outer statement.

## Inputs
* `κ` – tuning of the interval functions
* `K` – number of time points
* `f` – trees of the field
* `g` – trees of the output
* `x₀` – initial state
* `u` – input signal
* `x` – states of the run
* `y` – outputs of the run

## Hypotheses
* `h₀` – run starts at `x₀`
* `hx` – states follow the field
* `hy` – outputs follow the output equation

## Conclusion
* where the run succeeds, states and outputs lie in their boxes
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Matrix CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m r : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The boxes of the trees hold their values. -/
private theorem NonlinearSysDT.aux_evalTrees_mem [ToRat 𝕋] {κ : ℕ} {f : Fin r → DynExpr 𝕋}
    {X : Interval (Vec 𝕋 n)} {U : Interval (Vec 𝕋 m)} {Y : Interval (Vec 𝕋 r)}
    (h : NonlinearSysDT.step_evalTrees κ f X U = some Y) {x : Vec ℝ n} (hx : x ∈ X.toSet)
    {u : Vec ℝ m} (hu : u ∈ U.toSet) : -- --- CONCL ---
    (fun i => (f i).eval x u) ∈ Y.toSet := by -- --- PROOF ---
  unfold NonlinearSysDT.step_evalTrees at h
  split_ifs at h with hc
  obtain rfl := Option.some.inj h
  rw [Interval.materialise_eq]
  simp only [List.all_eq_true, List.mem_finRange, true_imp_iff] at hc
  exact fun i =>
    DynExpr.encloseFloat_mem_of_isInDomain (DynExpr.isRegularCheck_sound (hc i)).1 hx hu 0

/-- The run from a state in the box stays in the boxes. -/
private theorem NonlinearSysDT.aux_runTrees_mem [ToRat 𝕋] {κ : ℕ} {f : Fin n → DynExpr 𝕋}
    {g : Fin r → DynExpr 𝕋} {u : ℕ → Vec 𝕋 m} {x : ℕ → Vec ℝ n} {y : ℕ → Vec ℝ r}
    (hx : ∀ k i, x (k + 1) i = (f i).eval (x k) (toRealVec (u k)))
    (hy : ∀ k i, y k i = (g i).eval (x k) (toRealVec (u k))) : -- --- CONCL ---
    ∀ (K k : ℕ)
    (X : Interval (Vec 𝕋 n)) (L : List (Interval (Vec 𝕋 n) × Interval (Vec 𝕋 r))),
    NonlinearSysDT.step_runTrees κ f g u K k X = some L → x k ∈ X.toSet →
    L.length = K ∧ ∀ j (h : j < L.length), x (k + j) ∈ L[j].1.toSet ∧ y (k + j) ∈ L[j].2.toSet
  | 0, k, X, L, h, _ => by
    obtain rfl := Option.some.inj h
    exact ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | K + 1, k, X, L, h, hk => by
    have hu := Interval.mem_point (u k)
    simp only [NonlinearSysDT.step_runTrees, Option.bind_eq_bind, Option.pure_def,
      Option.bind_eq_some_iff] at h
    obtain ⟨Y, hY, h⟩ := h
    have hy0 : y k ∈ Y.toSet := by -- --- PROOF ---
      rw [show y k = _ from funext (hy k)]; exact NonlinearSysDT.aux_evalTrees_mem hY hk hu
    split_ifs at h with hK
    · -- the last time point
      obtain rfl := Option.some.inj h
      refine ⟨by simp [hK], fun j hj => ?_⟩
      obtain rfl : j = 0 := by simpa using hj
      exact ⟨hk, hy0⟩
    · -- one step, then the rest of the run
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨X', hX', rest, hrest, rfl⟩ := h
      have hx1 : x (k + 1) ∈ X'.toSet := by
        rw [show x (k + 1) = _ from funext (hx k)]
        exact NonlinearSysDT.aux_evalTrees_mem hX' hk hu
      obtain ⟨hl, ih⟩ := NonlinearSysDT.aux_runTrees_mem hx hy K (k + 1) X' rest hrest hx1
      refine ⟨by simp [hl], fun j hj => ?_⟩
      cases j with
      | zero => exact ⟨hk, hy0⟩
      | succ j =>
        have := ih j (by simpa using hj)
        rw [show k + (j + 1) = k + 1 + j by omega]
        exact this


-- =======================================  MAIN THEOREM  ======================================= --

theorem NonlinearSysDT.mem_simulateDynExpr [ToRat 𝕋] {κ K : ℕ} {f : Fin n → DynExpr 𝕋}
    {g : Fin r → DynExpr 𝕋} {x₀ : Vec 𝕋 n} {u : ℕ → Vec 𝕋 m}
    {x : ℕ → Vec ℝ n} {y : ℕ → Vec ℝ r} (h₀ : x 0 = toRealVec x₀)
    (hx : ∀ k i, x (k + 1) i = (f i).eval (x k) (toRealVec (u k)))
    (hy : ∀ k i, y k i = (g i).eval (x k) (toRealVec (u k))) : -- --- CONCL ---
    ∀ L ∈ NonlinearSysDT.simulateDynExpr κ f g x₀ u K,
      L.length = K ∧ ∀ k (h : k < L.length),
        x k ∈ L[k].1.toSet ∧ y k ∈ L[k].2.toSet := by -- --- PROOF ---
  intro L h
  obtain ⟨hl, H⟩ := NonlinearSysDT.aux_runTrees_mem hx hy K 0 _ L h
    (h₀ ▸ Interval.mem_point x₀)
  exact ⟨hl, fun k hk => by simpa using H k hk⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
