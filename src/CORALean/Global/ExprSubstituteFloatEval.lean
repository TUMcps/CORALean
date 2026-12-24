module

public import CORALean.Global.ExprFloatEval
public import CORALean.Global.ExprSubstituteFloat

@[expose] public section

/-!
# A substitution is the composition

The expression that `ExprData.substituteFloat` returns has at every point the value of the old one
at the values of the replacing expressions: every constructor keeps the value of its operation
(`ExprFloatEval.lean`).

## Inputs
* `values` – the expression of each variable
* `f` – expression
* `g` – the expression after the substitution
* `env` – value of every new variable

## Hypotheses
* `hf` – the substitution returns `g`

## Conclusion
* the value of `g` is that of `f` at the values of `values`
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- =======================================  MAIN THEOREM  ======================================= --

theorem ExprData.eval_substituteFloat (values : List (ExprData 𝕋)) (f : ExprData 𝕋)
    {g : ExprData 𝕋} (hf : f.substituteFloat values = .ok g) (env : ℕ → ℝ) : -- --- CONCL ---
    g.eval env = f.eval fun i => (values[i]?).elim 0 (eval env) := by -- --- PROOF ---
  -- the operands of a node of two
  have two : ∀ {a b : ExprData 𝕋} {k : ExprData 𝕋 → ExprData 𝕋 → Except String (ExprData 𝕋)}
      {g : ExprData 𝕋}, ((a.substituteFloat values).bind fun x =>
        (b.substituteFloat values).bind fun y => k x y) = .ok g →
        ∃ x y, a.substituteFloat values = .ok x ∧ b.substituteFloat values = .ok y ∧
          k x y = .ok g := by
    intro a b k g h
    cases ha : a.substituteFloat values with
    | error e => rw [ha] at h; cases h
    | ok x =>
      cases hb : b.substituteFloat values with
      | error e => rw [ha, hb] at h; cases h
      | ok y => exact ⟨x, y, rfl, rfl, by rw [ha, hb] at h; exact h⟩
  -- the operand of a node of one
  have one : ∀ {a : ExprData 𝕋} {k : ExprData 𝕋 → Except String (ExprData 𝕋)} {g : ExprData 𝕋},
      ((a.substituteFloat values).bind k) = .ok g →
        ∃ x, a.substituteFloat values = .ok x ∧ k x = .ok g := by
    intro a k g h
    cases ha : a.substituteFloat values with
    | error e => rw [ha] at h; cases h
    | ok x => exact ⟨x, rfl, by rw [ha] at h; exact h⟩
  -- the leaves
  induction f generalizing g with
  | const v =>
    obtain rfl := Except.ok.inj hf
    rfl
  | var i =>
    simp only [substituteFloat] at hf
    split at hf
    · rename_i e he
      obtain rfl := Except.ok.inj hf
      simp [eval, he]
    · cases hf
  -- the nodes of two operands
  | add a b iha ihb =>
    obtain ⟨x, y, hx, hy, h⟩ := two (k := fun x y => .ok (x.plusFloat y)) hf
    obtain rfl := Except.ok.inj h
    rw [eval_plusFloat, iha hx, ihb hy]
    rfl
  | sub a b iha ihb =>
    obtain ⟨x, y, hx, hy, h⟩ := two (k := fun x y => .ok (x.minusFloat y)) hf
    obtain rfl := Except.ok.inj h
    rw [eval_minusFloat, iha hx, ihb hy]
    rfl
  | mul a b iha ihb =>
    obtain ⟨x, y, hx, hy, h⟩ := two (k := fun x y => .ok (x.timesFloat y)) hf
    obtain rfl := Except.ok.inj h
    rw [eval_timesFloat, iha hx, ihb hy]
    rfl
  -- a quotient may raise
  | div a b iha ihb =>
    obtain ⟨x, y, hx, hy, h⟩ := two (k := fun x y => x.rdivideFloat y) hf
    rw [eval_rdivideFloat h, iha hx, ihb hy]
    rfl
  -- the nodes of one operand
  | neg a iha =>
    obtain ⟨x, hx, h⟩ := one (k := fun x => .ok x.negFloat) hf
    obtain rfl := Except.ok.inj h
    rw [eval_negFloat, iha hx]
    rfl
  | pow a n iha =>
    obtain ⟨x, hx, h⟩ := one (k := fun x => .ok (x.powIntFloat n)) hf
    obtain rfl := Except.ok.inj h
    rw [eval_powIntFloat, iha hx]
    rfl
  -- a real power, whose exponent may be an integer
  | rpow a p iha =>
    obtain ⟨x, hx, h⟩ := one (k := fun x => .ok (x.powRealFloat p)) hf
    obtain rfl := Except.ok.inj h
    rw [eval_powRealFloat, iha hx]
    rfl
  | fn f a iha =>
    obtain ⟨x, hx, h⟩ := one (k := fun x => .ok (.fn f x)) hf
    obtain rfl := Except.ok.inj h
    simp only [eval]
    rw [iha hx]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
