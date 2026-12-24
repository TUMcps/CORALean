module

public import CORALean.NN.Layers.Operations.EvalPolySecond
public import CORALean.NN.Layers.Definitions.EvalPoly
public import CORALean.ContSet.Taylm.Float.Theorems.RangeMulMem
public import CORALean.Global.Float.SoundFloatArithmetic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# `evalPolySecond` contains the second derivative

## Inputs
* `c` – coefficients, the constant first
* `X` – the interval

## Hypotheses
* none

## Conclusion
* the polynomial has a derivative and a second one, which `evalPolySecond` contains on `X`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float Float.FloatOps Float.SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The sum of two ranges contains the sum. -/
private theorem aux_add {a b : Interval 𝕋} {x y : ℝ} (hx : Taylm.IsInRange a x)
    (hy : Taylm.IsInRange b y) : Taylm.IsInRange (step_add a b) (x + y) :=
  ⟨(addDown_le_add _ _).trans (add_le_add hx.1 hy.1),
    (add_le_add hx.2 hy.2).trans (add_le_addUp _ _)⟩

/-- Horner's scheme on the reals, with the two derivatives, contained by the one on intervals. -/
private theorem aux_horner (X : Interval 𝕋) (L : List 𝕋) : -- --- CONCL ---
    ∃ q q1 q2 : ℝ → ℝ, (∀ x, q x = L.foldr (fun a r => toReal a + r * x) 0) ∧
      (∀ x, HasDerivAt q (q1 x) x) ∧ (∀ x, HasDerivAt q1 (q2 x) x) ∧
      ∀ x, Taylm.IsInRange X x →
        let z : Interval 𝕋 := ⟨zero, zero⟩
        let v := L.foldr (step_horner X) (z, z, z)
        Taylm.IsInRange v.1 (q x) ∧ Taylm.IsInRange v.2.1 (q1 x) ∧
          Taylm.IsInRange v.2.2 (q2 x) := by -- --- PROOF ---
  induction L with
  | nil =>
    refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => rfl, fun x => hasDerivAt_const x 0,
      fun x => hasDerivAt_const x 0, fun x _ => ?_⟩
    have h0 : Taylm.IsInRange (⟨zero, zero⟩ : Interval 𝕋) 0 := by
      simp [Taylm.IsInRange, toReal_zero]
    exact ⟨h0, h0, h0⟩
  | cons a L ih =>
    obtain ⟨q, q1, q2, hq, h1, h2, hm⟩ := ih
    -- one more coefficient: the product rule
    refine ⟨fun x => toReal a + q x * x, fun x => q x + q1 x * x,
      fun x => q1 x + q1 x + q2 x * x, fun x => by simp [hq], fun x => ?_, fun x => ?_,
      fun x hx => ?_⟩
    · have h : HasDerivAt (fun y => toReal a + q y * y) (q1 x * x + q x * 1) x :=
        HasDerivAt.const_add (toReal a) (HasDerivAt.mul (h1 x) (hasDerivAt_id x))
      exact HasDerivAt.congr_deriv h (by ring)
    · have h : HasDerivAt (fun y => q y + q1 y * y) (q1 x + (q2 x * x + q1 x * 1)) x :=
        HasDerivAt.add (h1 x) (HasDerivAt.mul (h2 x) (hasDerivAt_id x))
      exact HasDerivAt.congr_deriv h (by ring)
    · obtain ⟨m0, m1, m2⟩ := hm x hx
      have ha : Taylm.IsInRange (⟨a, a⟩ : Interval 𝕋) (toReal a) := ⟨le_rfl, le_rfl⟩
      exact ⟨aux_add ha (Taylm.rangeMul_mem m0 hx), aux_add m0 (Taylm.rangeMul_mem m1 hx),
        aux_add (aux_add m1 m1) (Taylm.rangeMul_mem m2 hx)⟩

/-- The Horner sum of the coefficients is the polynomial. -/
private theorem aux_evalPoly (c : Fin (n + 1) → 𝕋) (x : ℝ) : -- --- CONCL ---
    (List.ofFn c).foldr (fun a r => toReal a + r * x) 0
      = Real.evalPoly (fun k => toReal (c k)) x := by -- --- PROOF ---
  have h : ∀ (m : ℕ) (d : Fin m → 𝕋),
      (List.ofFn d).foldr (fun a r => toReal a + r * x) 0 = ∑ i, toReal (d i) * x ^ (i : ℕ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro d
      rw [List.ofFn_succ, List.foldr_cons, ih, Fin.sum_univ_succ, Finset.sum_mul]
      simp [pow_succ, mul_assoc]
  exact h _ c


-- =======================================  MAIN THEOREM  ======================================= --

theorem evalPolySecond_contains (c : Fin (n + 1) → 𝕋) (X : Interval 𝕋) : -- --- CONCL ---
    ∃ p1 p2 : ℝ → ℝ,
      (∀ x, HasDerivAt (Real.evalPoly fun k => toReal (c k)) (p1 x) x) ∧
      (∀ x, HasDerivAt p1 (p2 x) x) ∧
      ∀ x, Taylm.IsInRange X x → Taylm.IsInRange (evalPolySecond c X) (p2 x) := by -- --- PROOF ---
  obtain ⟨q, q1, q2, hq, h1, h2, hm⟩ := aux_horner X (List.ofFn c)
  have e : q = Real.evalPoly fun k => toReal (c k) :=
    funext fun x => (hq x).trans (aux_evalPoly c x)
  exact ⟨q1, q2, fun x => e ▸ h1 x, h2, fun x hx => (hm x hx).2.2⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
