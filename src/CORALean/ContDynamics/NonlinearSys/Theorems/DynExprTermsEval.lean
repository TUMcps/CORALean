module

public import CORALean.ContDynamics.NonlinearSys.Operations.DynExprTerms
public import CORALean.ContDynamics.NonlinearSys.Definitions.DynExprEval
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The terms of a polynomial tree have its value

Every step keeps the sum of the terms at a point.

## Inputs
* `f` – tree
* `x` – state of the system
* `u` – input of the system

## Hypotheses
* none

## Conclusion
* for a polynomial tree its value is the sum of the coefficients times the powers of the variables
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m N : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The value of a list of terms. -/
private noncomputable def aux_value (v : Fin N → ℝ) (s : List (Array ℕ × ℚ)) : ℝ :=
  (s.map fun t => (t.2 : ℝ) * ∏ i, v i ^ t.1.getD i 0).sum

/-- A term added. -/
private theorem aux_insert (v : Fin N → ℝ) (e : Array ℕ) (q : ℚ)
    (s : List (Array ℕ × ℚ)) : -- --- CONCL ---
    aux_value v (DynExpr.step_insert e q s) =
      q * ∏ i, v i ^ e.getD i 0 + aux_value v s := by -- --- PROOF ---
  induction s with
  | nil =>
    unfold DynExpr.step_insert
    split_ifs with h <;> simp [aux_value, h]
  | cons t l ih =>
    unfold DynExpr.step_insert
    split_ifs with h h0
    -- the terms cancel, add up, or the next one is looked at
    · have hq : ((t.2 : ℚ) : ℝ) + q = 0 := by exact_mod_cast h0
      simp only [aux_value, List.map_cons, List.sum_cons, h]
      linear_combination -(∏ i, v i ^ e.getD i 0) * hq
    · simp only [aux_value, List.map_cons, List.sum_cons, h]
      push_cast
      ring
    · simp only [aux_value, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      ring

/-- A multiple added. -/
private theorem aux_addScaled (v : Fin N → ℝ) (e : Array ℕ) (q : ℚ)
    (s l : List (Array ℕ × ℚ)) : -- --- CONCL ---
    aux_value v (DynExpr.step_addScaled N e q s l) =
      q * (∏ i, v i ^ e.getD i 0) * aux_value v s + aux_value v l := by -- --- PROOF ---
  induction s generalizing l with
  | nil => simp [DynExpr.step_addScaled, aux_value]
  | cons t s ih =>
    have h := ih (DynExpr.step_insert
      (Array.ofFn fun i : Fin N => e.getD i 0 + t.1.getD i 0) (q * t.2) l)
    rw [aux_insert] at h
    -- the exponents add up
    have hp : ∏ i : Fin N, v i ^ (Array.ofFn fun i : Fin N => e.getD i 0 + t.1.getD i 0).getD i 0
        = (∏ i, v i ^ e.getD i 0) * ∏ i, v i ^ t.1.getD i 0 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by simp [pow_add]
    rw [hp] at h
    refine h.trans ?_
    simp only [aux_value, List.map_cons, List.sum_cons]
    push_cast
    ring

/-- A product, term by term. -/
private theorem aux_mul (v : Fin N → ℝ) {s l r : List (Array ℕ × ℚ)}
    (h : DynExpr.step_mul N s l = some r) : -- --- CONCL ---
    aux_value v r = aux_value v s * aux_value v l := by -- --- PROOF ---
  unfold DynExpr.step_mul at h
  split_ifs at h
  rw [← Option.some.inj h]
  have key : ∀ (s acc : List (Array ℕ × ℚ)),
      aux_value v (s.foldl (fun acc t => DynExpr.step_addScaled N t.1 t.2 l acc) acc) =
        aux_value v s * aux_value v l + aux_value v acc := fun s => by
    induction s with
    | nil => simp [aux_value]
    | cons t s ih =>
      intro acc
      rw [List.foldl_cons, ih, aux_addScaled]
      simp only [aux_value, List.map_cons, List.sum_cons]
      ring
  rw [key]
  simp [aux_value]

/-- The term without a variable. -/
private theorem aux_one (v : Fin N → ℝ) : ∏ i : Fin N, v i ^ (Array.replicate N 0).getD i 0 = 1 :=
  Finset.prod_eq_one fun i _ => by simp

/-- The empty exponents. -/
private theorem aux_none (v : Fin N → ℝ) : ∏ i : Fin N, v i ^ (#[] : Array ℕ).getD i 0 = 1 :=
  Finset.prod_eq_one fun i _ => by simp

/-- A power, one factor after the other. -/
private theorem aux_pow (v : Fin N → ℝ) (s : List (Array ℕ × ℚ)) (k : ℕ) : -- --- CONCL ---
    ∀ r, DynExpr.step_pow N s k = some r → aux_value v r = aux_value v s ^ k := by -- --- PROOF ---
  induction k with
  | zero =>
    intro r h
    rw [DynExpr.step_pow, Option.some.injEq] at h
    rw [← h, aux_insert, aux_one]
    simp [aux_value]
  | succ k ih =>
    intro r h
    rw [DynExpr.step_pow, Option.bind_eq_some_iff] at h
    obtain ⟨l, hl, hr⟩ := h
    rw [aux_mul v hr, ih l hl, pow_succ, mul_comm]

/-- A variable. -/
private theorem aux_var (v : Fin N → ℝ) (i : ℕ) : -- --- CONCL ---
    aux_value v (DynExpr.step_var N i) = if h : i < N then v ⟨i, h⟩ else 0 := by -- --- PROOF ---
  unfold DynExpr.step_var
  split_ifs with h
  · have hp : ∏ j : Fin N, v j ^ (Array.ofFn fun j : Fin N => if j.val = i then 1 else 0).getD j 0
        = v ⟨i, h⟩ := by
      rw [Finset.prod_eq_single ⟨i, h⟩]
      · simp [h]
      · intro j _ hj
        simp [show j.val ≠ i from fun e => hj (Fin.ext e)]
      · simp
    simp only [aux_value, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hp]
    simp
  · simp [aux_value]

/-- A number. -/
private theorem aux_constant (v : Fin N → ℝ) {s : List (Array ℕ × ℚ)} {q : ℚ}
    (h : DynExpr.step_constant N s = some q) : -- --- CONCL ---
    aux_value v s = q := by -- --- PROOF ---
  unfold DynExpr.step_constant at h
  split at h
  · split_ifs at h with he
    simp only [aux_value, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, he, aux_one]
    rw [Option.some.inj h]
    ring
  · simp at h

/-- The value of the terms at the states and the inputs. -/
private theorem aux_eval (x : Vec ℝ n) (u : Vec ℝ m) (f : DynExpr 𝕋) : -- --- CONCL ---
    ∀ s, f.terms n m = some s → aux_value (Fin.append x u) s = f.eval x u := by -- --- PROOF ---
  induction f with
  | zero =>
    intro s h
    simp only [DynExpr.terms, Option.some.injEq] at h
    simp [← h, aux_value, DynExpr.eval]
  | one =>
    intro s h
    simp only [DynExpr.terms, Option.some.injEq] at h
    rw [← h, aux_insert, aux_one]
    simp [aux_value, DynExpr.eval]
  | const c =>
    intro s h
    simp only [DynExpr.terms, Option.some.injEq] at h
    rw [← h, aux_insert, aux_one, ToRat.toReal_toRat]
    simp [aux_value, DynExpr.eval]
  -- the variables
  | x i =>
    intro s h
    simp only [DynExpr.terms, Option.some.injEq] at h
    rw [← h, DynExpr.eval]
    split_ifs with hi
    · rw [aux_var, dif_pos (by omega)]
      exact Fin.append_left x u ⟨i, hi⟩
    · simp [aux_value]
  | u j =>
    intro s h
    simp only [DynExpr.terms, Option.some.injEq] at h
    rw [← h, DynExpr.eval, aux_var]
    split_ifs with h1 h2 h2
    · exact Fin.append_right x u ⟨j, h2⟩
    all_goals first | rfl | omega
  -- the operations, by the steps
  | add a b iha ihb =>
    intro s h
    simp only [DynExpr.terms, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨p, hp, q, hq, rfl⟩ := h
    rw [aux_addScaled, aux_none, iha p hp, ihb q hq, DynExpr.eval]
    push_cast
    ring
  | sub a b iha ihb =>
    intro s h
    simp only [DynExpr.terms, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨p, hp, q, hq, rfl⟩ := h
    rw [aux_addScaled, aux_none, iha p hp, ihb q hq, DynExpr.eval]
    push_cast
    ring
  | mul a b iha ihb =>
    intro s h
    simp only [DynExpr.terms, Option.bind_eq_some_iff] at h
    obtain ⟨p, hp, q, hq, hr⟩ := h
    rw [aux_mul _ hr, iha p hp, ihb q hq, DynExpr.eval]
  -- a quotient by a constant
  | div a b iha ihb =>
    intro s h
    simp only [DynExpr.terms, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨p, hp, q, hq, c, hc, rfl⟩ := h
    rw [aux_addScaled, aux_none, iha p hp, DynExpr.eval, ← ihb q hq, aux_constant _ hc]
    simp only [aux_value, List.map_nil, List.sum_nil]
    push_cast
    ring
  | neg a iha =>
    intro s h
    simp only [DynExpr.terms, Option.map_eq_some_iff] at h
    obtain ⟨p, hp, rfl⟩ := h
    rw [aux_addScaled, aux_none, iha p hp, DynExpr.eval]
    simp only [aux_value, List.map_nil, List.sum_nil]
    push_cast
    ring
  -- a power up to 16
  | pow a k iha =>
    intro s h
    simp only [DynExpr.terms] at h
    split_ifs at h with hk
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨p, hp, hr⟩ := h
    rw [aux_pow _ _ _ _ hr, iha p hp, DynExpr.eval, if_pos hk.1]
  | _ => intro s h; simp [DynExpr.terms] at h


-- =======================================  MAIN THEOREM  ======================================= --

theorem DynExpr.terms_eval {f : DynExpr 𝕋} (x : Vec ℝ n) (u : Vec ℝ m) :
    ∀ s ∈ f.terms n m, f.eval x u = (s.map fun t => (t.2 : ℝ) *
      ∏ i, (Fin.append x u : Fin (n + m) → ℝ) i ^ t.1.getD i 0).sum :=
  fun s h => (aux_eval x u f s h).symm

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
