module

public import CORALean.ContDynamics.NonlinearARX.Operations.ReachFloat
public import CORALean.ContDynamics.NonlinearARX.Theorems.EvalStateSpaceTrees
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynModelThirdFloatEncloses
public import CORALean.ContDynamics.NonlinearSysDT.Theorems.ReachFloatOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.Basic
public import CORALean.ContSet.Zonotope.Float.Theorems.CartProdExact
public import CORALean.ContSet.Zonotope.Float.Theorems.ProjectOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.ToRealVecMemPoint

@[expose] public section

/-!
# The float output sets of a nonlinear ARX model hold every run

The windows of a run are a run of the state-space form (`eval_stateSpaceTrees`), which starts in the
product of the given outputs and the first input sets, so `NonlinearSysDT.reachFloat_outer` places
every window and its newest output.

## Inputs
* `ps` – the order of the elementary functions' series
* `κ` – tensor order
* `oe` – order the deviations are reduced to for the quadratic map
* `ρ` – order of the reachable sets
* `f` – the trees of the next output
* `Y₀` – the window of the first `p` outputs
* `U` – the inputs at each time point
* `K` – number of time points
* `L` – the output sets
* `y` – the outputs of a run
* `u` – its inputs

## Hypotheses
* `hL` – every step succeeded
* `hy` – the first outputs lie in their sets
* `hu` – the inputs lie in their sets
* `hs` – the outputs follow the model

## Conclusion
* the output of each time point lies in its set
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {q m p : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

omit [ToRat 𝕋] in
/-- The window of the first inputs lies in the product of their sets. -/
private theorem aux_inputWindow {U : ℕ → Zonotope (Vec 𝕋 m)} {u : ℕ → Vec ℝ m} (j : ℕ)
    (hu : ∀ k < j, u k ∈ (U k).toSet) : -- --- CONCL ---
    NonlinearARX.stack j u 0 ∈ (NonlinearARX.step_inputWindow U j).toSet := by -- --- PROOF ---
  induction j with
  | zero =>
    have h0 : NonlinearARX.stack 0 u 0 = toRealVec (fun _ => FloatOps.zero : Vec 𝕋 (0 * m)) := by
      funext s
      exact absurd s.isLt (by simp)
    rw [h0]
    exact Zonotope.toRealVec_mem_point _
  | succ j ih =>
    refine Zonotope.project_outer _ _ ⟨Fin.append (NonlinearARX.stack j u 0) (u j), ?_, ?_⟩
    · rw [Zonotope.cartProd_exact]
      exact ⟨(_, _), ⟨ih fun k hk => hu k (Nat.lt_succ_of_lt hk), hu j (Nat.lt_succ_self j)⟩, rfl⟩
    · -- the last block of the longer window is the newest input
      funext s
      show Fin.append (NonlinearARX.stack j u 0) (u j) (Fin.cast (Nat.succ_mul j m) s)
        = u (0 + s.val / m) (finProdFinEquiv.symm s).2
      have hs : s.val < j * m + m := s.isLt.trans_eq (Nat.succ_mul j m)
      have hdm := Nat.div_add_mod s.val m
      by_cases h : s.val < j * m
      · have e : Fin.cast (Nat.succ_mul j m) s = Fin.castAdd m ⟨s.val, h⟩ := rfl
        rw [e, Fin.append_left]
        rfl
      · have e : Fin.cast (Nat.succ_mul j m) s
            = Fin.natAdd (j * m) ⟨s.val - j * m, by omega⟩ := Fin.ext (by simp; omega)
        have e1 : s.val / m = j :=
          Nat.div_eq_of_lt_le (by omega) (hs.trans_eq (Nat.succ_mul j m).symm)
        rw [e, Fin.append_right, Nat.zero_add, e1]
        congr 1
        refine Fin.ext ?_
        show s.val - j * m = s.val % m
        rw [e1, Nat.mul_comm] at hdm
        omega


-- =======================================  MAIN THEOREM  ======================================= --

theorem NonlinearARX.reachFloat_outer {ps κ oe ρ : ℕ} {f : Fin q → DynExpr 𝕋}
    {Y₀ : Zonotope (Vec 𝕋 (p * q))} {U : ℕ → Zonotope (Vec 𝕋 m)} {K : ℕ}
    {L : List (Zonotope (Vec 𝕋 q))} (hL : L ∈ NonlinearARX.reachFloat ps κ oe ρ f Y₀ U K)
    {y : ℕ → Vec ℝ q} {u : ℕ → Vec ℝ m} (hy : NonlinearARX.stack p y 0 ∈ Y₀.toSet)
    (hu : ∀ k < max p K, u k ∈ (U k).toSet)
    (hs : ∀ k, k + p < K → ∀ i, y (k + p) i
      = (f i).eval (NonlinearARX.stack p y k) (NonlinearARX.stack (p + 1) u k)) : -- --- CONCL ---
    ∀ k < K, ∃ Y ∈ L[k]?, y k ∈ Y.toSet := by -- --- PROOF ---
  unfold NonlinearARX.reachFloat at hL
  split_ifs at hL with hp
  swap
  · simp at hL
  simp only [Zonotope.materialise_eq] at hL
  obtain ⟨Ls, hLs, rfl⟩ := Option.map_eq_some_iff.mp hL
  -- 1. the windows of the run are a run of the state-space form
  let sys : NonlinearSys (p * q + p * m) m :=
    ⟨fun x v s => (NonlinearARX.stateSpaceTrees (p := p) m f s).eval x v, 0, fun _ _ => 0⟩
  have hrun := NonlinearSysDT.reachFloat_outer (sys := sys)
    (NonlinearSys.dynModelThirdFloat_encloses fun _ _ => rfl) hLs
    (x := fun k => Fin.append (NonlinearARX.stack p y k) (NonlinearARX.stack p u k))
    (u := fun k => u (k + p)) (by
      rw [Zonotope.cartProd_exact]
      exact ⟨(_, _), ⟨hy, aux_inputWindow p fun k hk => hu k (lt_max_of_lt_left hk)⟩, rfl⟩)
    (fun i hi => by
      rw [Nat.zero_add, Nat.add_comm]
      exact hu _ (lt_max_of_lt_right (by omega)))
    (fun i hi => NonlinearARX.eval_stateSpaceTrees f (hs _ (by omega)))
  intro k hk
  have hlen : (List.ofFn fun a : Fin p => Y₀.project fun b : Fin q =>
      finProdFinEquiv (a, b)).length = p := List.length_ofFn
  rcases Nat.lt_or_ge k p with h | h
  · -- 2. a given output, a block of the window
    refine ⟨Y₀.project fun b : Fin q => finProdFinEquiv (⟨k, h⟩, b), ?_, ?_⟩
    · rw [List.getElem?_append_left (by rw [hlen]; exact h)]
      simp [h]
    · convert Zonotope.project_outer _ _ ⟨_, hy, rfl⟩ using 1
      funext b
      simp [NonlinearARX.stack]
  · -- 3. the newest output of the step `k - p`
    obtain ⟨S, hS, hmem⟩ := hrun (k - p) (by omega)
    refine ⟨_, ?_, Zonotope.project_outer _ (fun b : Fin q => Fin.castAdd (p * m)
      (finProdFinEquiv (⟨p - 1, Nat.sub_lt hp one_pos⟩, b))) ⟨_, hmem, ?_⟩⟩
    · rw [List.getElem?_append_right (by rw [hlen]; exact h), hlen, List.getElem?_map,
        Option.mem_def.mp hS]
      rfl
    · funext b
      simp only [Fin.append_left, NonlinearARX.stack, Equiv.symm_apply_apply]
      congr 1
      omega

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
