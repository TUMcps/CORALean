module

public import CORALean.Global.ExprSubstituteFloatEval
public import CORALean.HybridDynamics.Operations.NonlinearResetResolveCora

@[expose] public section

/-!
# The resolved nonlinear reset reads every slot at its binding

The expressions `NonlinearReset.resolveCora` returns, at any values of the variables, are the
expressions of the reset with the states unchanged and each input slot replaced by the value of its
binding: the global input, or the output of the component it is bound to.

## Inputs
* `f` – expressions of the reset in the states and the slots
* `n` – number of states
* `outputs` – output expressions of the components
* `binds` – binding of every slot
* `out` – resolved expressions
* `env` – values of the states and the global inputs
* `k` – index of an expression of the reset
* `e` – that expression

## Hypotheses
* `h` – the resolution succeeds
* `he` – `e` is expression `k`

## Conclusion
* resolved expression `k` is `e` at the bound values
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A successful `mapM` holds, at every index, the result of the entry there. -/
private theorem NonlinearReset.aux_mapM_get {α β : Type} (g : α → Except String β)
    (f : List α) {r : List β} (h : f.mapM g = .ok r) (k : ℕ) (a : α)
    (ha : f[k]? = some a) : -- --- CONCL ---
    ∃ b, r[k]? = some b ∧ g a = .ok b := by -- --- PROOF ---
  induction f generalizing r k with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    cases hx : g x with
    | error e => rw [hx] at h; cases h
    | ok y =>
      cases hs : xs.mapM g with
      | error e => rw [hx, hs] at h; cases h
      | ok ys =>
        rw [hx, hs] at h
        obtain rfl := Except.ok.inj h
        cases k with
        | zero =>
          obtain rfl : x = a := by simpa using ha
          exact ⟨y, rfl, hx⟩
        | succ k => simpa using ih hs k (by simpa using ha)


-- =======================================  MAIN THEOREM  ======================================= --

theorem NonlinearReset.resolveCora_apply (f : List (ExprData 𝕋)) (n : ℕ)
    (outputs : List (List (ExprData 𝕋))) (binds : List (Option ℕ × ℕ)) {out : List (ExprData 𝕋)}
    (h : NonlinearReset.resolveCora f n outputs binds = .ok out) (env : ℕ → ℝ) (k : ℕ)
    (e : ExprData 𝕋) (he : f[k]? = some e) : -- --- CONCL ---
    ∃ g, out[k]? = some g ∧ g.eval env = e.eval fun i =>
      if i < n then env i else (binds[i - n]?).elim 0 fun slot => match slot.1 with
        | none => env (n + slot.2)
        | some c => (outputs[c]? >>= (·[slot.2]?)).elim 0
            (ExprData.eval env) := by -- --- PROOF ---
  unfold NonlinearReset.resolveCora at h
  -- the expression of a slot
  set slot : Option ℕ × ℕ → Except String (ExprData 𝕋) := fun p => match p.1 with
    | none => pure (ExprData.var (n + p.2))
    | some c => match outputs[c]? >>= (·[p.2]?) with
      | some e => pure e
      | none => throw s!"resolve: output {p.2} of component {c} is not given" with hslot
  change (binds.mapM slot >>= fun slots =>
    f.mapM (ExprData.substituteFloat ((List.range n).map ExprData.var ++ slots))) = .ok out at h
  -- the slots resolve, then the expressions are substituted
  cases hs : binds.mapM slot with
  | error err => rw [hs] at h; cases h
  | ok slots =>
    rw [hs] at h
    obtain ⟨g, hg, hsub⟩ := NonlinearReset.aux_mapM_get _ f h k e he
    refine ⟨g, hg, ?_⟩
    rw [ExprData.eval_substituteFloat _ _ hsub env]
    congr 1
    funext i
    by_cases hi : i < n
    · rw [if_pos hi, List.getElem?_append_left (by simpa using hi)]
      simp [hi, ExprData.eval]
    rw [if_neg hi, List.getElem?_append_right (by simpa using Nat.le_of_not_lt hi),
      List.length_map, List.length_range]
    -- the slots are as many as the bindings, each the expression of its binding
    have hlen : ∀ (l : List (Option ℕ × ℕ)) (r : List (ExprData 𝕋)),
        l.mapM slot = .ok r → r.length = l.length := by
      intro l
      induction l with
      | nil => intro r hr; obtain rfl := Except.ok.inj hr; rfl
      | cons a l ih =>
        intro r hr
        rw [List.mapM_cons] at hr
        cases ha : slot a with
        | error err => rw [ha] at hr; cases hr
        | ok y =>
          cases hl : l.mapM slot with
          | error err => rw [ha, hl] at hr; cases hr
          | ok ys =>
            rw [ha, hl] at hr
            obtain rfl := Except.ok.inj hr
            simp [ih ys hl]
    -- a slot beyond the bindings reads nothing, else its binding's expression
    cases hb : binds[i - n]? with
    | none =>
      rw [List.getElem?_eq_none ((hlen _ _ hs).le.trans (List.getElem?_eq_none_iff.1 hb))]
      rfl
    | some p =>
      obtain ⟨y, hy, hsy⟩ := NonlinearReset.aux_mapM_get slot binds hs (i - n) p hb
      rw [hy]
      obtain ⟨c, l⟩ := p
      -- a global input, else an output expression
      cases c with
      | none =>
        obtain rfl := Except.ok.inj hsy
        rfl
      | some c =>
        simp only [hslot] at hsy
        cases ho : outputs[c]? >>= (·[l]?) with
        | none => rw [ho] at hsy; cases hsy
        | some o =>
          rw [ho] at hsy
          obtain rfl := Except.ok.inj hsy
          change outputs[c]?.bind (·[l]?) = some o at ho
          change ExprData.eval env o = (outputs[c]?.bind (·[l]?)).elim 0 (ExprData.eval env)
          rw [ho]
          rfl

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
