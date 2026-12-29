module

public import CORALean.Global.SpaceExData
public import CORALean.Global.ExprSame
public import CORALean.Global.SpaceExConditionFloat

@[expose] public section

/-!
# The product of the automata of a SpaceEx network

CORA.cpp's `priv_product` of two components: a location per pair of locations, the second counting
fastest. Its flow holds the derivatives of both and its invariant the conditions of both. A jump
with a label that both automata use happens together with each jump of the other on that label, its
guard and reset those of both; any other jump happens alone. A variable that both assign must get
one value.

## Inputs
* `a` – locations of the first automaton
* `b` – locations of the second automaton

## Output
* the locations of the product, or an error for two different values of one variable
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]


/-- Adds one assignment: a variable that is there already must get the same value. -/
def SpaceEx.addAssignment (a : List (ℕ × ExprData 𝕋)) (y : ℕ × ExprData 𝕋) :
    Except String (List (ℕ × ExprData 𝕋)) :=
  match a.find? fun x => x.1 == y.1 with
  | none => pure (a ++ [y])
  | some x =>
    if x.2.sameText y.2 then pure a
    else throw "converter_issue: two components give one variable different values"

/-- Both lists of assignments. -/
def SpaceEx.join (a b : List (ℕ × ExprData 𝕋)) : Except String (List (ℕ × ExprData 𝕋)) :=
  b.foldlM SpaceEx.addAssignment a

/-- The labels of the jumps of an automaton. -/
def SpaceEx.labels (a : List (SpaceEx.Mode 𝕋)) : List String :=
  (a.flatMap fun m => m.jumps.map (·.label)).filter (· != "")

/-- The jumps from the pair of the locations `i` and `j`, `n` the locations of the second
automaton and `shared` the labels of both. -/
def SpaceEx.productJumps (n i j : ℕ) (shared : List String) (s t : List (SpaceEx.Jump 𝕋)) :
    Except String (List (SpaceEx.Jump 𝕋)) := do
  let first ← s.mapM fun x =>
    if !shared.contains x.label then pure [{ x with target := x.target * n + j }]
    else (t.filter fun y => y.label == x.label).mapM fun y => do
      let reset ← SpaceEx.join x.reset y.reset
      pure (⟨x.target * n + y.target, x.label, x.guard ++ y.guard, reset⟩ : SpaceEx.Jump 𝕋)
  let alone := (t.filter fun y => !shared.contains y.label).map fun y =>
    { y with target := i * n + y.target }
  pure (first.flatten ++ alone)


/-- The location of the product for the locations `i` of `a` and `j` of `b`. -/
def SpaceEx.productMode (n : ℕ) (shared : List String) (i j : ℕ) (s t : SpaceEx.Mode 𝕋) :
    Except String (SpaceEx.Mode 𝕋) := do
  let flow ← SpaceEx.join s.flow t.flow
  let jumps ← SpaceEx.productJumps n i j shared s.jumps t.jumps
  pure ⟨flow, s.invariant ++ t.invariant, jumps⟩


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The product of two automata. -/
def SpaceEx.productModes (a b : List (SpaceEx.Mode 𝕋)) :
    Except String (List (List (SpaceEx.Mode 𝕋))) :=
  let shared := (SpaceEx.labels a).filter (SpaceEx.labels b).contains
  a.zipIdx.mapM fun s =>
    b.zipIdx.mapM fun t => SpaceEx.productMode b.length shared s.2 t.2 s.1 t.1

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
