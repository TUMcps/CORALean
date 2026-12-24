module

public import CORALean.Specification.SyntaxTree.SyntaxTree

@[expose] public section

/-!
# An expression without intervals

The operators of `syntaxTree.m` applied to variables, trees and stored numbers, before
`SyntaxTree.buildFloat` gives every node its interval.

## Inputs
* `𝕋` – format of the floats
* `n` – number of variables

## Output
* expression
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- ========================================  MAIN TYPE  ========================================= --

/-- An expression over the operators of `SyntaxTree`. -/
inductive SyntaxTree.Shape (𝕋 : Type) (n : ℕ)
  /-- The variable `i`. -/
  | var (i : Fin n)
  /-- A function of one tree. -/
  | unary (op : SyntaxTree.Unary) (s : SyntaxTree.Shape 𝕋 n)
  /-- An operation of two trees. -/
  | binary (op : SyntaxTree.Binary) (s₁ s₂ : SyntaxTree.Shape 𝕋 n)
  /-- An operation of a number and a tree. -/
  | numLeft (op : SyntaxTree.Binary) (c : 𝕋) (s : SyntaxTree.Shape 𝕋 n)
  /-- An operation of a tree and a number. -/
  | numRight (op : SyntaxTree.Binary) (s : SyntaxTree.Shape 𝕋 n) (c : 𝕋)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
