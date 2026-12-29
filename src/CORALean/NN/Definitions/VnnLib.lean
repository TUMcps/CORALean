module

public import CORALean.Global.Float.Instances.Real.Instances
public import Mathlib.Algebra.BigOperators.Group.List.Basic

@[expose] public section

/-!
# VNN-LIB: the terms and formulas of a file

A VNN-LIB file (www.vnnlib.org) states assertions about the inputs and outputs of networks, written
as lists `(op a b …)`. `VnnLib.Tree` is such a list, `VnnLib.Tree.value` the value of a term at
given variables, `VnnLib.Tree.Holds` the meaning of a formula. Terms are linear in every file that
`VnnLib.parse` accepts; their meaning here is for any product.
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- ========================================  MAIN TYPE  ========================================= --

/-- The tree of a statement: an atom, or a list `(t₁ t₂ …)` of trees. -/
inductive VnnLib.Tree where
  | atom (s : String)
  | list (ts : List VnnLib.Tree)

/-- How the atoms are read: which are numbers, and which name the variable `(output, number)`. -/
structure VnnLib.Reading (𝕋 : Type) where
  num : String → Option 𝕋
  var : String → Option (Bool × ℕ)

mutual

/-- The value of a term at the variables `z`: a number, a variable, or a sum, difference or
product of terms. An atom without a meaning has the value `0`; a term that is read has none. -/
noncomputable def VnnLib.Tree.value (R : VnnLib.Reading ℝ) (z : Bool × ℕ → ℝ) : VnnLib.Tree → ℝ
  | .atom s => match R.num s with
    | some v => v
    | none => match R.var s with
      | some x => z x
      | none => 0
  | .list (.atom "*" :: ts) => (VnnLib.Tree.values R z ts).prod
  | .list (.atom "+" :: ts) => (VnnLib.Tree.values R z ts).sum
  | .list [.atom "-", t] => -t.value R z
  | .list (.atom "-" :: t :: ts) => t.value R z - (VnnLib.Tree.values R z ts).sum
  | .list _ => 0

/-- The values of the terms. -/
noncomputable def VnnLib.Tree.values (R : VnnLib.Reading ℝ) (z : Bool × ℕ → ℝ) :
    List VnnLib.Tree → List ℝ
  | [] => []
  | t :: ts => t.value R z :: VnnLib.Tree.values R z ts
end

mutual

/-- The formula holds at the variables `z`: a conjunction, a disjunction, or a comparison of two
terms. The strict comparisons are read as the closed ones. -/
def VnnLib.Tree.Holds (R : VnnLib.Reading ℝ) (z : Bool × ℕ → ℝ) : VnnLib.Tree → Prop
  | .list (.atom "and" :: ts) => VnnLib.Tree.HoldsAll R z ts
  | .list (.atom "or" :: ts) => VnnLib.Tree.HoldsAny R z ts
  | .list [.atom op, a, b] =>
    match op with
    | "<=" | "<" => a.value R z ≤ b.value R z
    | ">=" | ">" => b.value R z ≤ a.value R z
    | "==" => a.value R z = b.value R z
    | _ => False
  | _ => False

/-- All formulas hold. -/
def VnnLib.Tree.HoldsAll (R : VnnLib.Reading ℝ) (z : Bool × ℕ → ℝ) : List VnnLib.Tree → Prop
  | [] => True
  | t :: ts => t.Holds R z ∧ VnnLib.Tree.HoldsAll R z ts

/-- One of the formulas holds. -/
def VnnLib.Tree.HoldsAny (R : VnnLib.Reading ℝ) (z : Bool × ℕ → ℝ) : List VnnLib.Tree → Prop
  | [] => False
  | t :: ts => t.Holds R z ∨ VnnLib.Tree.HoldsAny R z ts
end

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
