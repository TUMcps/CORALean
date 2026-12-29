module

public import CORALean.NN.Definitions.VnnLib

@[expose] public section

/-!
# VNN-LIB: the data of a file

What `VnnLib.parse` reads and returns: tokens, declarations, linear constraints, and the property as
cases, each an interval and relations of the inputs with a union of polytopes of the outputs.
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- ========================================  MAIN TYPE  ========================================= --

/-- A parenthesis or an atom. -/
inductive VnnLib.Token where
  | opened
  | closed
  | atom (s : String)

/-- Where the text is read: between atoms, in a comment, or in an atom with its open brackets. -/
inductive VnnLib.LexState where
  | outside
  | comment
  | inAtom (chars : List Char) (depth : ℤ)

/-- A declared variable: its first element is the number `offset` of the inputs or outputs. -/
structure VnnLib.Variable where
  name : String
  output : Bool
  offset : ℕ
  shape : List ℕ

/-- A declared network of version 2.0. -/
structure VnnLib.Network where
  name : String
  declared : List VnnLib.Variable := []
  equalTo : String := ""
  isomorphicTo : String := ""

/-- What the statements have declared so far; the names last declared first. -/
structure VnnLib.Declarations where
  version : ℕ := 1
  inputs : ℕ := 0
  outputs : ℕ := 0
  names : List VnnLib.Variable := []
  networks : List VnnLib.Network := []

/-- A linear form: `∑ coefficient * variable + constant`, the terms in the order of the text. -/
structure VnnLib.Linear (𝕋 : Type) where
  terms : List ((Bool × ℕ) × 𝕋)
  constant : 𝕋

/-- The constraint `∑ row + constant ≤ 0` over the inputs or over the outputs. -/
structure VnnLib.Atom (𝕋 : Type) where
  output : Bool
  row : List (ℕ × 𝕋)
  constant : 𝕋

/-- The rows `row ≤ offset` of a polytope of the outputs. -/
abbrev VnnLib.Rows (𝕋 : Type) := List (List (ℕ × 𝕋) × 𝕋)

/-- A union of intersections of constraints. -/
abbrev VnnLib.Conjuncts (𝕋 : Type) := List (List (VnnLib.Atom 𝕋))

/-- Inputs in an interval that satisfy relations, and the union of the polytopes of their outputs;
`none` is no bound. -/
structure VnnLib.Case (𝕋 : Type) where
  lo : List (Option 𝕋)
  hi : List (Option 𝕋)
  relations : List (VnnLib.Atom 𝕋)
  polytopes : List (VnnLib.Rows 𝕋)

/-- A case while it is filled from one conjunct, and the rows of its polytope. -/
abbrev VnnLib.Filling (𝕋 : Type) := VnnLib.Case 𝕋 × VnnLib.Rows 𝕋

/-- The property of a file. -/
structure VnnLib.Property (𝕋 : Type) where
  version : ℕ
  inputs : ℕ
  outputs : ℕ
  cases : List (VnnLib.Case 𝕋)
  networks : List VnnLib.Network

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
