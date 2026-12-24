module

public import CORALean.Specification.SyntaxTree.Definitions.ShapeEvalFloat
public import CORALean.Specification.SyntaxTree.Operations.BuildFloat
public import CORALean.Specification.SyntaxTree.Theorems.NodeFloatSound
public import CORALean.Specification.SyntaxTree.Theorems.SoundMinusFloat
public import CORALean.Specification.SyntaxTree.Theorems.SoundMinusNumLeftFloat
public import CORALean.Specification.SyntaxTree.Theorems.SoundMinusNumRightFloat
public import CORALean.Specification.SyntaxTree.Theorems.SoundPlusFloat
public import CORALean.Specification.SyntaxTree.Theorems.SoundPlusNumLeftFloat
public import CORALean.Specification.SyntaxTree.Theorems.SoundPlusNumRightFloat
public import CORALean.Specification.SyntaxTree.Theorems.SoundTimesFloat
public import CORALean.Specification.SyntaxTree.Theorems.SoundTimesNumLeftFloat
public import CORALean.Specification.SyntaxTree.Theorems.SoundTimesNumRightFloat

@[expose] public section

/-!
# The tree of an expression is sound

Where `SyntaxTree.buildFloat` returns a tree, every node holds the range of its part of the
expression over the box, and the tree stands for the expression.

## Inputs
* `p` – tuning of the elementary functions
* `k` – tuning of `π` and of the Newton steps
* `steps` – Newton steps of the roots
* `s` – expression

## Hypotheses
* none

## Conclusion
* sound tree with the values of the expression
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ} {B : Float.Interval
    (Vec 𝕋 n)}


-- =======================================  MAIN THEOREM  ======================================= --

theorem SyntaxTree.buildFloat_sound (p k steps : ℕ) (s : SyntaxTree.Shape 𝕋 n) : -- --- CONCL ---
    ∀ t ∈ SyntaxTree.buildFloat p k steps B s,
      SyntaxTree.IsSoundFloat B t ∧ ∀ x, t.eval x = s.eval x := by -- --- PROOF ---
  induction s with
  | var i =>
    intro t h
    simp only [SyntaxTree.buildFloat, Option.mem_def, Option.some.injEq] at h
    subst h
    exact ⟨fun x hx => hx i, fun x => rfl⟩
  | unary op s ih =>
    intro t h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨h1, h2⟩ := ih a ha
    obtain ⟨g1, g2⟩ := SyntaxTree.nodeFloat_sound op h1 t h
    exact ⟨g1, fun x => (g2 x).trans (congrArg op.fn (h2 x))⟩
  | binary op s₁ s₂ ih₁ ih₂ =>
    -- both operands are sound, the operator decides the theorem
    intro t h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨h1, e1⟩ := ih₁ a ha
    obtain ⟨h2, e2⟩ := ih₂ b hb
    cases op with
    | plus => exact ⟨SyntaxTree.isSound_plusFloat h1 h2, fun x => congrArg₂ (· + ·) (e1 x) (e2 x)⟩
    | minus => exact ⟨SyntaxTree.isSound_minusFloat h1 h2, fun x => congrArg₂ (· - ·) (e1 x) (e2 x)⟩
    | times => exact ⟨SyntaxTree.isSound_timesFloat h1 h2, fun x => congrArg₂ (· * ·) (e1 x) (e2 x)⟩
  -- a number on one side
  | numLeft op c s ih =>
    intro t h
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨h1, e1⟩ := ih a ha
    cases op with
    | plus => exact ⟨SyntaxTree.isSound_plusNumLeftFloat c h1, fun x => congrArg (toReal c + ·)
        (e1 x)⟩
    | minus => exact ⟨SyntaxTree.isSound_minusNumLeftFloat c h1, fun x => congrArg (toReal c - ·)
        (e1 x)⟩
    | times => exact ⟨SyntaxTree.isSound_timesNumLeftFloat c h1, fun x => congrArg (toReal c * ·)
        (e1 x)⟩
  -- and on the other side
  | numRight op s c ih =>
    intro t h
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨h1, e1⟩ := ih a ha
    cases op with
    | plus => exact ⟨SyntaxTree.isSound_plusNumRightFloat c h1, fun x => congrArg (· + toReal c)
        (e1 x)⟩
    | minus => exact ⟨SyntaxTree.isSound_minusNumRightFloat c h1, fun x => congrArg (· - toReal c)
        (e1 x)⟩
    | times => exact ⟨SyntaxTree.isSound_timesNumRightFloat c h1, fun x => congrArg (· * toReal c)
        (e1 x)⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
