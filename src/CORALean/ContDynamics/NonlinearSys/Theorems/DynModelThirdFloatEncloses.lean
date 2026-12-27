module

public import CORALean.ContDynamics.NonlinearSys.Operations.DynModelThirdFloat
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprDiffHasDerivAt
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprEncloseFloatMemOfIsInDomain
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprEncloseRowsFloatEq
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprEvalDiffDiffComm
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprIsRegularCheckSound
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprIteratedFDerivThree
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprThirdEncloseFloatMem
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynModelFloatDerivMem
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynModelFloatDom
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynModelFloatEncloses

@[expose] public section

/-!
# The third-order model of a field given by trees encloses it

On the segment from the expansion point to `(x, u)` each component is a function of one variable
whose first three derivatives are sums over the trees' derivatives. Rolle's theorem three times
gives the expansion with Lagrange's remainder; its third derivative at a point of the segment is
the cubic form of matrices from the boxes (`thirdEncloseFloat_mem`).

## Inputs
* `p` – the order of the elementary functions' series
* `f` – the trees of the field
* `sys` – the system

## Hypotheses
* `hsys` – the trees are the field of the system

## Conclusion
* the model encloses the system
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic Matrix

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The third-order expansion on `[0, 1]` with a Lagrange remainder, by Rolle's theorem. -/
private theorem aux_taylor3 {g G₁ G₂ G₃ : ℝ → ℝ}
    (hg : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (G₁ s) s)
    (h1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt G₁ (G₂ s) s)
    (h2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt G₂ (G₃ s) s) : -- --- CONCL ---
    ∃ c ∈ Set.Icc (0 : ℝ) 1, g 1 = g 0 + G₁ 0 + G₂ 0 / 2 + G₃ c / 6 := by -- --- PROOF ---
  obtain ⟨K, hK⟩ : ∃ K, K = g 1 - g 0 - G₁ 0 - G₂ 0 / 2 := ⟨_, rfl⟩
  -- 1. `φ = g - g 0 - G₁ 0 s - G₂ 0 s² / 2 - K s³` vanishes at both ends
  have hφ : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s => g s - g 0 - G₁ 0 * s - G₂ 0 / 2 * s ^ 2 - K * s ^ 3)
        (G₁ s - G₁ 0 - G₂ 0 / 2 * (2 * s) - K * (3 * s ^ 2)) s := fun s hs =>
    (((((hg s hs).sub_const (g 0)).sub ((hasDerivAt_id s).const_mul (G₁ 0))).sub
      ((hasDerivAt_pow 2 s).const_mul (G₂ 0 / 2))).sub
        ((hasDerivAt_pow 3 s).const_mul K)).congr_deriv (by simp)
  obtain ⟨s₁, hs₁, e₁⟩ := exists_hasDerivAt_eq_zero
    (f' := fun s => G₁ s - G₁ 0 - G₂ 0 / 2 * (2 * s) - K * (3 * s ^ 2)) zero_lt_one
    (fun s hs => (hφ s hs).continuousAt.continuousWithinAt) (by simp [hK])
    (fun s hs => hφ s (Set.Ioo_subset_Icc_self hs))
  -- 2. its derivative vanishes at `0` and `s₁`, so the second derivative at some `s₂`
  have hψ : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s => G₁ s - G₁ 0 - G₂ 0 / 2 * (2 * s) - K * (3 * s ^ 2))
        (G₂ s - G₂ 0 - K * (6 * s)) s := fun s hs =>
    ((((h1 s hs).sub_const (G₁ 0)).sub
      (((hasDerivAt_id s).const_mul 2).const_mul (G₂ 0 / 2))).sub
        (((hasDerivAt_pow 2 s).const_mul 3).const_mul K)).congr_deriv (by simp; ring_nf; simp)
  obtain ⟨s₂, hs₂, e₂⟩ := exists_hasDerivAt_eq_zero
    (f' := fun s => G₂ s - G₂ 0 - K * (6 * s)) hs₁.1
    (fun s hs => (hψ s ⟨hs.1, hs.2.trans hs₁.2.le⟩).continuousAt.continuousWithinAt)
    (by simp; linarith) (fun s hs => hψ s ⟨hs.1.le, hs.2.le.trans hs₁.2.le⟩)
  -- 3. once more: `G₃ = 6 K` at some `c`
  have hχ : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s => G₂ s - G₂ 0 - K * (6 * s)) (G₃ s - K * 6) s := fun s hs =>
    (((h2 s hs).sub_const (G₂ 0)).sub
      (((hasDerivAt_id s).const_mul 6).const_mul K)).congr_deriv (by simp)
  have hs₂1 : s₂ ≤ 1 := (hs₂.2.trans hs₁.2).le
  obtain ⟨c, hc, e₃⟩ := exists_hasDerivAt_eq_zero (f' := fun s => G₃ s - K * 6) hs₂.1
    (fun s hs => (hχ s ⟨hs.1, hs.2.trans hs₂1⟩).continuousAt.continuousWithinAt)
    (by simp; linarith) (fun s hs => hχ s ⟨hs.1.le, hs.2.le.trans hs₂1⟩)
  refine ⟨c, ⟨hc.1.le, hc.2.le.trans hs₂1⟩, ?_⟩
  linarith

/-- An entry of a vector built from a function. -/
private theorem aux_get_ofFn {α : Type} {k : ℕ} (g : Fin k → α) (i : Fin k) :
    (Vector.ofFn g).get i = g i := by
  show (Vector.ofFn g)[i.val] = g i
  simp

omit [ToRat 𝕋] in
/-- A box holds the segment from one of its points to another. -/
private theorem aux_line_mem {k : ℕ} {I : Interval (Vec 𝕋 k)} {y y' : Vec ℝ k}
    (hy : y ∈ I.toSet) (hy' : y' ∈ I.toSet) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    y' + s • (y - y') ∈ I.toSet := by
  simpa [AffineMap.lineMap_apply, add_comm] using
    (Interval.convex_toSet I).add_smul_sub_mem hy' hy hs

omit [ToRat 𝕋] in
/-- The value of the second derivative by the lower variable first is that in the given order. -/
private theorem aux_diff_sorted {e : DynExpr 𝕋} {x : Vec ℝ n} {u : Vec ℝ m}
    (he : e.IsRegularAt x u) (hd : ∀ v : Fin (n + m), (e.diff n v).IsRegularAt x u)
    (a b : Fin (n + m)) : -- --- CONCL ---
    ((e.diff n ↑(min a b)).diff n ↑(max a b)).eval x u
      = ((e.diff n a).diff n b).eval x u := by -- --- PROOF ---
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h]
    exact DynExpr.eval_diff_diff_comm he hd

/-- Three variables, the first two in order, are a permutation of the three sorted ones. -/
private theorem aux_sort3_perm {d : ℕ} (a b c : Fin d) : -- --- CONCL ---
    ∃ σ : Equiv.Perm (Fin 3), ![c, max a b, min a b]
      = ![(NonlinearSys.step_sort3 a b c).2.2, (NonlinearSys.step_sort3 a b c).2.1,
          (NonlinearSys.step_sort3 a b c).1] ∘ σ
      ∧ (NonlinearSys.step_sort3 a b c).1 ≤ (NonlinearSys.step_sort3 a b c).2.1
      ∧ (NonlinearSys.step_sort3 a b c).2.1 ≤ (NonlinearSys.step_sort3 a b c).2.2
      := by -- --- PROOF ---
  -- the last variable is the largest, the middle or the smallest one
  have key : ∀ l h : Fin d, l ≤ h → (min a b = l) → (max a b = h) →
      (h ≤ c ∧ NonlinearSys.step_sort3 a b c = (l, h, c)) ∨
      (l ≤ c ∧ c ≤ h ∧ NonlinearSys.step_sort3 a b c = (l, c, h)) ∨
      (c ≤ l ∧ NonlinearSys.step_sort3 a b c = (c, l, h)) := by
    intro l h hlh hl hh
    have e1 : min a (min b c) = min l c := by rw [← hl, min_assoc]
    have e2 : max a (max b c) = max h c := by rw [← hh, max_assoc]
    simp only [NonlinearSys.step_sort3, hl, hh, e1, e2]
    rcases le_total h c with h1 | h1
    · exact Or.inl ⟨h1, by simp [h1, hlh, hlh.trans h1]⟩
    · rcases le_total l c with h2 | h2
      · exact Or.inr (Or.inl ⟨h2, h1, by simp [h1, h2]⟩)
      · exact Or.inr (Or.inr ⟨h2, by simp [h1, h2]⟩)
  have hm : min a b ≤ max a b := min_le_max
  rcases key _ _ hm rfl rfl with ⟨h1, h⟩ | ⟨h1, h2, h⟩ | ⟨h1, h⟩ <;> rw [h]
  · exact ⟨1, by simp, hm, h1⟩
  · exact ⟨Equiv.swap 0 1, by funext i; fin_cases i <;> rfl, h1, h2⟩
  · exact ⟨Equiv.swap 1 2 * Equiv.swap 0 1, by funext i; fin_cases i <;> rfl, h1, hm⟩

/-- An ascending entry of a table that is complete is a range. -/
private theorem aux_thirdTable_mem {p : ℕ} {X : Interval (Vec 𝕋 n)} {U : Interval (Vec 𝕋 m)}
    {e : DynExpr 𝕋} (hok : NonlinearSys.step_thirdOk (NonlinearSys.step_thirdTable p X U e) = true)
    {x : Vec ℝ n} {u : Vec ℝ m} (hx : x ∈ X.toSet) (hu : u ∈ U.toSet)
    (he : e.IsRegularAt x u) (h1 : ∀ a : Fin (n + m), (e.diff n a).IsRegularAt x u)
    (h2 : ∀ a b : Fin (n + m), ((e.diff n ↑(min a b)).diff n ↑(max a b)).IsRegularAt x u)
    (a b c : Fin (n + m)) : -- --- CONCL ---
    (((e.diff n ↑(min a b)).diff n ↑(max a b)).diff n c).eval x u
      ∈ Set.Icc
        (toReal ((NonlinearSys.step_thirdEntry (NonlinearSys.step_thirdTable p X U e) a b c).inf 0))
        (toReal ((NonlinearSys.step_thirdEntry (NonlinearSys.step_thirdTable p X U e) a b c).sup 0))
    := by -- --- PROOF ---
  obtain ⟨σ, hσ, hasc⟩ := aux_sort3_perm a b c
  set s := NonlinearSys.step_sort3 a b c with hs
  -- the sorted variables ascend, so their entry was computed
  simp only [NonlinearSys.step_thirdOk, List.all_eq_true, List.mem_finRange, forall_const,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hok
  have hsome := (hok s.1 s.2.1 s.2.2).resolve_left (not_not.mpr hasc)
  simp only [NonlinearSys.step_thirdTable, aux_get_ofFn, if_pos hasc] at hsome
  obtain ⟨I, hI⟩ := Option.isSome_iff_exists.mp hsome
  have hentry : NonlinearSys.step_thirdEntry (NonlinearSys.step_thirdTable p X U e) a b c = I := by
    simp only [NonlinearSys.step_thirdEntry, NonlinearSys.step_thirdTable, aux_get_ofFn]
    rw [← hs, if_pos hasc, hI, Option.getD_some]
  rw [hentry, ← DynExpr.iteratedFDeriv_three he (h1 _) (h2 a b)]
  -- the same iterated derivative, the directions permuted
  have h := DynExpr.thirdEncloseFloat_mem I hI x hx u hu σ
  have hv : (![DynExpr.unitDir c, DynExpr.unitDir (max a b), DynExpr.unitDir (min a b)] :
      Fin 3 → Vec ℝ n × Vec ℝ m)
        = ![DynExpr.unitDir s.2.2, DynExpr.unitDir s.2.1, DynExpr.unitDir s.1] ∘ σ := by
    have h3 := congrArg (fun g : Fin 3 → Fin (n + m) => fun i =>
      (DynExpr.unitDir (g i) : Vec ℝ n × Vec ℝ m)) hσ
    have hl : ∀ r t q : Fin (n + m), (fun i => (DynExpr.unitDir (![r, t, q] i) : Vec ℝ n × Vec ℝ m))
        = ![DynExpr.unitDir r, DynExpr.unitDir t, DynExpr.unitDir q] := fun r t q => by
      funext i; fin_cases i <;> rfl
    calc _ = _ := (hl _ _ _).symm
      _ = _ := h3
      _ = _ := by rw [← hl]; rfl
  rw [hv]
  exact h


-- =======================================  MAIN THEOREM  ======================================= --

theorem NonlinearSys.dynModelThirdFloat_encloses {p : ℕ} {f : Fin n → DynExpr 𝕋}
    {sys : NonlinearSys n m}
    (hsys : ∀ x u, sys.f x u = fun i => (f i).eval x u) : -- --- CONCL ---
    (NonlinearSys.dynModelThirdFloat p n m f).Encloses sys := by -- --- PROOF ---
  refine ⟨NonlinearSys.dynModelFloat_encloses hsys, ?_⟩
  intro X U xs us T hT hDs hxs hus x hx u hu
  -- the tables are complete, and `T` reads them
  simp only [NonlinearSys.dynModelThirdFloat, Interval.materialise_eq, aux_get_ofFn,
    Option.mem_def, Option.ite_none_right_eq_some, Bool.and_eq_true, List.all_eq_true,
    List.mem_finRange, forall_const, Option.some.injEq] at hT
  obtain ⟨⟨hD, hok⟩, rfl⟩ := hT
  set x₀ := toRealVec xs
  set u₀ := toRealVec us
  set dx := x - x₀
  set du := u - u₀
  have hp : x₀ ∈ (Interval.point xs).toSet := Interval.mem_point (α := Vec 𝕋 n) xs
  have hq : u₀ ∈ (Interval.point us).toSet := Interval.mem_point (α := Vec 𝕋 m) us
  -- 1. the trees are smooth at every point of the boxes
  have hreg : ∀ i, ∀ {y : Vec ℝ n} {v : Vec ℝ m}, y ∈ X.toSet → v ∈ U.toSet →
      (f i).IsRegularAt y v ∧ (∀ a : Fin (n + m), ((f i).diff n a).IsRegularAt y v)
        ∧ ∀ a b : Fin (n + m), (((f i).diff n ↑(min a b)).diff n ↑(max a b)).IsRegularAt y v :=
    fun i y v hy hv =>
    have hs := fun {e : DynExpr 𝕋} (h : e.isRegularCheck p X U = true) =>
      (DynExpr.isRegularCheck_sound h).2 y hy v hv
    ⟨hs ((NonlinearSys.dynModelFloat_dom hD).1 i),
      fun a => hs ((NonlinearSys.dynModelFloat_dom hD).2.1 i a),
      fun a b => hs ((NonlinearSys.dynModelFloat_dom hD).2.2 i a b)⟩
  -- 2. the expansion per row, along the segment
  have hrow : ∀ i, ∃ c ∈ Set.Icc (0 : ℝ) 1, (f i).eval x u = (f i).eval x₀ u₀
      + ∑ v : Fin (n + m), ((f i).diff n v).eval x₀ u₀ * Fin.append dx du v
      + (∑ v : Fin (n + m), (∑ w : Fin (n + m), (((f i).diff n v).diff n w).eval x₀ u₀
          * Fin.append dx du w) * Fin.append dx du v) / 2
      + (∑ v : Fin (n + m), (∑ w : Fin (n + m), (∑ t : Fin (n + m),
          ((((f i).diff n ↑(min v w)).diff n ↑(max v w)).diff n t).eval (x₀ + c • dx) (u₀ + c • du)
            * Fin.append dx du t) * Fin.append dx du w) * Fin.append dx du v) / 6 := by
    intro i
    have hr := fun s hs => hreg i (aux_line_mem (s := s) hx hxs hs)
      (aux_line_mem (s := s) hu hus hs)
    obtain ⟨c, hc, h⟩ := aux_taylor3 (g := fun s => (f i).eval (x₀ + s • dx) (u₀ + s • du))
      (fun s hs => DynExpr.hasDerivAt_eval_line (hr s hs).1)
      -- the second derivatives with the lower variable first, which the check covers
      (G₂ := fun s => ∑ v : Fin (n + m), (∑ w : Fin (n + m),
        (((f i).diff n ↑(min v w)).diff n ↑(max v w)).eval (x₀ + s • dx) (u₀ + s • du)
          * Fin.append dx du w) * Fin.append dx du v)
      (fun s hs => (HasDerivAt.fun_sum fun v _ => ((DynExpr.hasDerivAt_eval_line
        ((hr s hs).2.1 v)).mul_const _)).congr_deriv (by
          refine Finset.sum_congr rfl fun v _ => ?_
          congr 1
          exact Finset.sum_congr rfl fun w _ => by
            rw [aux_diff_sorted (hr s hs).1 (hr s hs).2.1]))
      (fun s hs => HasDerivAt.fun_sum fun v _ => (HasDerivAt.fun_sum fun w _ =>
        ((DynExpr.hasDerivAt_eval_line ((hr s hs).2.2 v w)).mul_const _)).mul_const _)
    refine ⟨c, hc, ?_⟩
    have h0 := hreg i hxs hus
    have hs := aux_diff_sorted h0.1 h0.2.1
    push_cast at hs
    simpa [dx, du, hs] using h
  choose c hc hceq using hrow
  -- 3. the boxes hold the derivatives at the point, and the third ones on the segment
  obtain ⟨_, hJx, hJu, hH⟩ := NonlinearSys.dynModelFloat_deriv_mem (xs := fun _ => x₀)
    (us := fun _ => u₀) hDs (fun _ => hp) (fun _ => hq)
  refine ⟨_, hJx, _, hJu, _, hH, fun i j => fun k l =>
    ((((f i).diff n ↑(min j k)).diff n ↑(max j k)).diff n l).eval (x₀ + c i • dx) (u₀ + c i • du),
    fun i j => ?_, ?_⟩
  · rintro ⟨k, l⟩
    have hz := aux_line_mem hx hxs (hc i)
    have hw := aux_line_mem hu hus (hc i)
    exact aux_thirdTable_mem (hok i) hz hw (hreg i hz hw).1 (hreg i hz hw).2.1 (hreg i hz hw).2.2
      j k l
  -- 4. the sums
  · rw [hsys, hsys]
    funext i
    have hsplit : ∀ J : Fin (n + m) → ℝ, ∑ v, J v * Fin.append dx du v
        = ∑ j : Fin n, J (Fin.castAdd m j) * dx j + ∑ j : Fin m, J (Fin.natAdd n j) * du j := by
      intro J
      rw [Fin.sum_univ_add]
      simp
    rw [Pi.sub_apply, hceq i, hsplit]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.val_castAdd, Fin.val_natAdd]
    simp only [dx, du, mul_comm (Fin.append _ _ _)]
    ring

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
