module

public import CORALean.Global.ExprSubstituteFloatEval
public import CORALean.HybridDynamics.Operations.NonlinearResetLiftCora

@[expose] public section

/-!
# `NonlinearReset.liftCora` at the bound states is the old reset

For an injective `stateBind`, the expression `liftCora` puts at the state `stateBind j` reads over
the reals as the expression `j` of the reset, at the bound states and inputs of the larger space:
the exactness statement for CORA.cpp's `lift` of a nonlinear reset.

## Inputs
* `f` – expressions of the reset
* `stateBind` – state index map
* `inputBind` – input index map
* `id` – identity outside the bound states
* `out` – lifted expressions
* `env` – values of the variables of the larger space
* `j` – bound state

## Hypotheses
* `hlen` – one expression per state
* `hinj` – state index map injective
* `h` – the substitution succeeds

## Conclusion
* lifted expression at a bound state reads as the old one
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m N : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A successful `mapM` holds, at every index, the result of the entry there. -/
private theorem NonlinearReset.aux_mapM_getElem {α β : Type} (g : α → Except String β)
    (f : List α) {r : List β} (h : f.mapM g = .ok r) (k : ℕ) (a : α)
    (ha : f[k]? = some a) : -- --- CONCL ---
    ∃ b, r[k]? = some b ∧ g a = .ok b := by -- --- PROOF ---
  -- by induction on the list, the two results of the head taken apart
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
        obtain rfl : y :: ys = r := Except.ok.inj h
        cases k with
        | zero =>
          obtain rfl : x = a := by simpa using ha
          exact ⟨y, rfl, hx⟩
        | succ k => simpa using ih hs k (by simpa using ha)

/-- Writing the entries of `bound` to distinct places leaves the entry `j` at its place. -/
private theorem NonlinearReset.aux_foldl_set {α : Type} (bound : List α) (bind : Fin n → Fin N)
    (hinj : Function.Injective bind) (j : Fin n) (e : α) (he : bound[j.val]? = some e)
    (l : List (Fin n)) (acc : List α) (hacc : acc.length = N)
    (hj : j ∈ l ∨ acc[(bind j).val]? = some e) : -- --- CONCL ---
    (l.foldl (fun acc k => match bound[k.val]? with
      | some v => acc.set (bind k).val v
      | none => acc) acc)[(bind j).val]? = some e := by -- --- PROOF ---
  -- by induction: the entry is written at `j` and no other step writes to its place
  induction l generalizing acc with
  | nil => simpa using hj
  | cons k l ih =>
    rw [List.foldl_cons]
    -- the step keeps the length
    refine ih _ (by split <;> simp [hacc]) ?_
    by_cases hk : k = j
    · subst hk
      right
      rw [he]
      exact List.getElem?_set_self (by rw [hacc]; exact (bind k).isLt)
    · rcases hj with hj | hj
      · exact Or.inl ((List.mem_cons.1 hj).resolve_left (Ne.symm hk))
      · right
        have hne : (bind k).val ≠ (bind j).val := fun h => hk (hinj (Fin.ext h))
        split
        · rw [List.getElem?_set_ne hne]
          exact hj
        · exact hj


-- =======================================  MAIN THEOREM  ======================================= --

theorem NonlinearReset.liftCora_bind (f : List (ExprData 𝕋)) (hlen : f.length = n)
    (stateBind : Fin n → Fin N) (hinj : Function.Injective stateBind) (inputBind : Fin m → ℕ)
    (id : Bool) {out : List (ExprData 𝕋)}
    (h : NonlinearReset.liftCora f N stateBind inputBind id = .ok out) (env : ℕ → ℝ)
    (j : Fin n) : -- --- CONCL ---
    ∃ e g, f[j.val]? = some e ∧ out[(stateBind j).val]? = some g ∧ g.eval env = e.eval fun i =>
      (((List.finRange n).map (fun j => (.var (stateBind j).val : ExprData 𝕋)) ++
        (List.finRange m).map (fun j => .var (N + inputBind j)))[i]?).elim 0
          (ExprData.eval env) := by -- --- PROOF ---
  -- the substitution of every expression succeeded
  unfold NonlinearReset.liftCora at h
  dsimp only at h
  cases hb : f.mapM (ExprData.substituteFloat
      ((List.finRange n).map (fun j => (.var (stateBind j).val : ExprData 𝕋)) ++
        (List.finRange m).map (fun j => .var (N + inputBind j)))) with
  | error e => rw [hb] at h; cases h
  | ok bound =>
    rw [hb] at h
    have hout := Except.ok.inj h
    have he : f[j.val]? = some (f[j.val]'(by omega)) := List.getElem?_eq_getElem (by omega)
    obtain ⟨g, hg, hsub⟩ := NonlinearReset.aux_mapM_getElem _ f hb j.val _ he
    -- the bound place holds the substituted expression
    refine ⟨_, g, he, ?_, ExprData.eval_substituteFloat _ _ hsub env⟩
    rw [← hout]
    have hfold := NonlinearReset.aux_foldl_set bound stateBind hinj j g hg (List.finRange n)
      ((List.range N).map fun i => if id then ExprData.var i else ExprData.const (zero : 𝕋))
      (by rw [List.length_map, List.length_range]) (Or.inl (List.mem_finRange j))
    -- the two folds differ only in how the elaborator named their case split
    convert hfold using 4
    funext k
    cases bound[k.val]? <;> rfl

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
