module

public import CORALean.Specification.SyntaxTree.Definitions.ShapeFloat
public import CORALean.Specification.SyntaxTree.Operations.NodeFloat

@[expose] public section

/-!
# The syntax tree of an expression over a box

Every node of the expression with its interval over the box `B`, by the constructors of
`syntaxTree.m`; none where a node is not certified (`SyntaxTree.nodeFloat`).

## Inputs
* `p` – tuning of the elementary functions
* `k` – tuning of `π` and of the Newton steps
* `steps` – Newton steps of the roots
* `B` – box of the variables

## Output
* tree with the interval of every node
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The tree of an expression with the ranges over `B`, none where a node is refused. -/
def SyntaxTree.buildFloat (p k steps : ℕ) (B : Float.Interval (Vec 𝕋 n)) :
    SyntaxTree.Shape 𝕋 n → Option (Float.SyntaxTree 𝕋 n)
  | .var i => some (.var i ⟨fun _ => B.inf i, fun _ => B.sup i⟩)
  | .unary op s => (buildFloat p k steps B s).bind (SyntaxTree.nodeFloat p k steps op)
  | .binary op a b => (buildFloat p k steps B a).bind fun s => (buildFloat p k steps B b).map
      fun t =>
    match op with
    | .plus => SyntaxTree.plusFloat s t
    | .minus => SyntaxTree.minusFloat s t
    | .times => SyntaxTree.timesFloat s t
  | .numLeft op c a => (buildFloat p k steps B a).map fun t =>
    match op with
    | .plus => SyntaxTree.plusNumLeftFloat c t
    | .minus => SyntaxTree.minusNumLeftFloat c t
    | .times => SyntaxTree.timesNumLeftFloat c t
  | .numRight op a c => (buildFloat p k steps B a).map fun t =>
    match op with
    | .plus => SyntaxTree.plusNumRightFloat t c
    | .minus => SyntaxTree.minusNumRightFloat t c
    | .times => SyntaxTree.timesNumRightFloat t c

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
