module

public import CORALean.HybridDynamics.Parallel.Operations.SlotValue
public import CORALean.HybridDynamics.Operations.LinearResetResolveCora

@[expose] public section

/-!
# The resolved reset reads every slot at its binding

At the reals the reset `LinearReset.resolveCora` returns, evaluated at a state and the global
inputs, is the reset with the inputs `A x + B v` where each slot of `v` has the value of its
binding: the global input, or the output of the component it is bound to.

## Inputs
* `A` – state matrix of the reset
* `B` – input matrix, one column per slot
* `C` – output matrices of the components on the joint state
* `binds` – binding of every slot
* `out` – resolved matrices
* `x` – state
* `u` – global inputs
* `r` – a row

## Hypotheses
* `h` – the resolution succeeds

## Conclusion
* the resolved reset is the reset at the bound values
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {q N S g : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearReset.resolveCora_apply (A : Mat ℝ q N) (B : Mat ℝ q S) (C : List (Σ p, Mat ℝ p N))
    (binds : Fin S → Option ℕ × ℕ) {out : Mat ℝ q N × Mat ℝ q g}
    (h : LinearReset.resolveCora A B C g binds = .ok out) (x : Fin N → ℝ) (u : Fin g → ℝ)
    (r : Fin q) : -- --- CONCL ---
    ∑ s, out.1 r s * x s + ∑ b, out.2 r b * u b
      = ∑ s, A r s * x s
        + ∑ s, B r s * ParallelHybridAutomaton.slotValue C x u
            (some (binds s)) := by -- --- PROOF ---
  set v := fun s => ParallelHybridAutomaton.slotValue C x u (some (binds s)) with hv
  set val := fun m : Mat ℝ q N × Mat ℝ q g =>
    ∑ s, m.1 r s * x s + ∑ b, m.2 r b * u b with hval
  -- one slot adds its column times its value
  have step : ∀ (acc next : Mat ℝ q N × Mat ℝ q g) (s : Fin S),
      LinearReset.step_addSlotCora B C acc (s, binds s) = .ok next →
        val next = val acc + B r s * v s := by
    intro acc next s hs
    unfold LinearReset.step_addSlotCora at hs
    dsimp only at hs
    simp only [hv]
    -- a slot bound to a global input, else to an output
    rcases hb : binds s with ⟨_ | d, l⟩
    -- the output's row is added to `A`
    · rw [hb] at hs
      dsimp only at hs
      split at hs
      · rename_i hl
        obtain rfl := Except.ok.inj hs
        have e : ∀ b : Fin g,
            addUp (acc.2 r b) (mulUp (B r s) (if b.val = l then one else zero)) * u b
              = acc.2 r b * u b + if b = ⟨l, hl⟩ then B r s * u b else 0 := by
          intro b
          change (acc.2 r b + B r s * (if b.val = l then (1 : ℝ) else 0)) * u b = _
          -- only the column of the global input `l` gains
          by_cases hbl : b = ⟨l, hl⟩
          · subst hbl
            simp [add_mul]
          · have : b.val ≠ l := fun h => hbl (Fin.ext h)
            simp [hbl, this]
        simp only [hval, ParallelHybridAutomaton.slotValue, dif_pos hl, e,
          Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        ring
      · cases hs
    -- an output: the component and its row exist, else the step raises
    · rw [hb] at hs
      dsimp only at hs
      rcases hd : C[d]? with _ | ⟨p, Cd⟩
      · rw [hd] at hs
        cases hs
      · rw [hd] at hs
        dsimp only at hs
        split at hs
        · rename_i hl
          obtain rfl := Except.ok.inj hs
          have e : ∀ t : Fin N, addUp (acc.1 r t) (mulUp (B r s) (Cd ⟨l, hl⟩ t)) * x t
              = acc.1 r t * x t + B r s * (Cd ⟨l, hl⟩ t * x t) := by
            intro t
            change (acc.1 r t + B r s * Cd ⟨l, hl⟩ t) * x t = _
            ring
          simp only [hval, ParallelHybridAutomaton.slotValue, hd, dif_pos hl, e,
            Finset.sum_add_distrib, Finset.mul_sum]
          ring
        · cases hs
  -- all slots, one after the other
  have all : ∀ (l : List (Fin S)) (acc : Mat ℝ q N × Mat ℝ q g),
      (l.map fun s => (s, binds s)).foldlM (LinearReset.step_addSlotCora B C) acc = .ok out →
        val out = val acc + (l.map fun s => B r s * v s).sum := by
    intro l
    induction l with
    | nil =>
      intro acc ha
      obtain rfl := Except.ok.inj ha
      simp
    | cons s l ih =>
      intro acc ha
      rw [List.map_cons, List.foldlM_cons] at ha
      cases hs : LinearReset.step_addSlotCora B C acc (s, binds s) with
      | error e => rw [hs] at ha; cases ha
      | ok next =>
        rw [hs] at ha
        rw [ih next ha, step acc next s hs, List.map_cons, List.sum_cons, add_assoc]
  have := all (List.finRange S) (A, fun _ _ => zero) h
  -- at the start only `A` is there
  have hzero : val (A, fun _ _ => zero) = ∑ s, A r s * x s := by
    have : ∀ b : Fin g, (zero : ℝ) * u b = 0 := fun b => zero_mul _
    simp only [hval, this, Finset.sum_const_zero, add_zero]
  rw [hzero, ← Fin.sum_univ_def] at this
  exact this

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
