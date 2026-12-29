module

public import CORALean.Global.SpaceExData
public import CORALean.Global.ExprAffineFloat
public import CORALean.Global.ExprSame
public import CORALean.Global.ExprSubstituteFloat

@[expose] public section

/-!
# The conditions of a SpaceEx formula and their set

CORA.cpp's `priv_condition`, `priv_region` and `aux_bound` of the SpaceEx converter. A relation of
two expressions is a condition `f ≤ 0`, `f < 0` or `f = 0`. The conditions of an invariant, a guard
or a forbidden region are a polytope if every one is affine: one row each, two opposite rows are an
equality and a repeated row is taken once. Otherwise they are a level set of the functions of the
states. The initial states are the interval of the bounds that the conditions on one variable give;
conditions on several variables are ignored.

## Inputs
* `cmp` – how the sides compare
* `lhs` – left side
* `rhs` – right side

## Output
* the condition; the other definitions give the rows of the polytope, the functions of the level
  set and the bounds of a list of them
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]


/-- Two scalars of equal value. -/
def SpaceEx.same (x y : 𝕋) : Bool := le x y && le y x

/-- Two lists of scalars of equal values. -/
def SpaceEx.sameList (x y : List 𝕋) : Bool :=
  x.length == y.length && (x.zip y).all fun p => SpaceEx.same p.1 p.2

/-- Whether the rows are `a x ≤ b` and `-a x ≤ -b`. -/
def SpaceEx.opposite (p q : SpaceEx.Row 𝕋) : Bool :=
  !p.equality && !q.equality && SpaceEx.same p.b (FloatOps.neg q.b) &&
    SpaceEx.sameList p.a (q.a.map FloatOps.neg)

/-- Whether the two rows are one. -/
def SpaceEx.sameRow (p q : SpaceEx.Row 𝕋) : Bool :=
  p.equality == q.equality && SpaceEx.same p.b q.b && SpaceEx.sameList p.a q.a

/-- Adds a row: not twice, and as an equality if its opposite is there. -/
def SpaceEx.addRow (row : SpaceEx.Row 𝕋) : List (SpaceEx.Row 𝕋) → List (SpaceEx.Row 𝕋)
  | [] => [row]
  | r :: rest =>
    if SpaceEx.opposite r row then { r with equality := true } :: rest
    else if SpaceEx.sameRow r row || SpaceEx.sameRow r { row with equality := true } then r :: rest
    else r :: SpaceEx.addRow row rest

/-- Whether `f` and `g` are written `a - b` and `b - a`. -/
def SpaceEx.oppositeExpr : ExprData 𝕋 → ExprData 𝕋 → Bool
  | .sub a b, .sub c d => a.sameText d && b.sameText c
  | _, _ => false

/-- Sets the first function that `p` picks to an equality, if `equality`. -/
def SpaceEx.mark (p : ExprData 𝕋 → Bool) (equality : Bool) :
    List (ExprData 𝕋 × Bool) → List (ExprData 𝕋 × Bool)
  | [] => []
  | (g, e) :: rest =>
    if p g then (g, e || equality) :: rest else (g, e) :: SpaceEx.mark p equality rest


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The condition of a relation: `lhs - rhs`, or for `>` and `≥` `rhs - lhs`; the words true and
false are `-1 ≤ 0` and `1 ≤ 0`. -/
def SpaceEx.conditionFloat [SoundFloatArithmetic 𝕋] [ToRat 𝕋] (cmp : SpaceEx.Compare)
    (lhs rhs : ExprData 𝕋) : SpaceEx.Condition 𝕋 :=
  match cmp with
  | .always => ⟨.const (FloatOps.neg one), false, false⟩
  | .never => ⟨.const one, false, false⟩
  | .le => ⟨lhs.minusFloat rhs, false, false⟩
  | .lt => ⟨lhs.minusFloat rhs, false, true⟩
  | .ge => ⟨rhs.minusFloat lhs, false, false⟩
  | .gt => ⟨rhs.minusFloat lhs, false, true⟩
  | .eq => ⟨lhs.minusFloat rhs, true, false⟩

/-- The polytope of affine conditions: whether a condition without variables fails, and the rows.
`none` if a condition is not affine. -/
def SpaceEx.polytopeFloat (elem : ExprFn → 𝕋 → Except String 𝕋) (vars : List ℕ) :
    List (SpaceEx.Condition 𝕋) → Bool → List (SpaceEx.Row 𝕋) →
      Except String (Option (Bool × List (SpaceEx.Row 𝕋)))
  | [], empty, rows => pure (some (empty, rows))
  | c :: rest, empty, rows => do
    let some (a, k) ← c.f.affineFloat elem | pure none
    if a.isEmpty then
      let fails := if c.equality then !SpaceEx.same k zero else !(le k zero)
      SpaceEx.polytopeFloat elem vars rest (empty || fails) rows
    else if a.all fun p => vars.contains p.1 then
      let row : SpaceEx.Row 𝕋 := ⟨vars.map fun v => (a.lookup v).getD zero,
        if SpaceEx.same k zero then zero else FloatOps.neg k, c.equality⟩
      SpaceEx.polytopeFloat elem vars rest empty (SpaceEx.addRow row rows)
    else throw "wrong_value: a condition on a variable that is no state"

/-- The functions of the level set of the conditions, the variables replaced by `values`; with
`true` for an equality. -/
def SpaceEx.levelSetFloat [SoundFloatArithmetic 𝕋] [ToRat 𝕋] (values : List (ExprData 𝕋)) :
    List (SpaceEx.Condition 𝕋) → List (ExprData 𝕋 × Bool) →
      Except String (List (ExprData 𝕋 × Bool))
  | [], out => pure out
  | c :: rest, out => do
    let g ← c.f.substituteFloat values
    if !c.equality && out.any fun e => SpaceEx.oppositeExpr e.1 g then
      SpaceEx.levelSetFloat values rest (SpaceEx.mark (SpaceEx.oppositeExpr · g) true out)
    else if out.any fun e => e.1.sameText g then
      SpaceEx.levelSetFloat values rest (SpaceEx.mark (·.sameText g) c.equality out)
    else SpaceEx.levelSetFloat values rest (out ++ [(g, c.equality)])

/-- The bounds that one condition gives: `a x + k ≤ 0` bounds `x` by `-k / a` from above for
`a > 0` and from below for `a < 0`. -/
def SpaceEx.boundFloat (elem : ExprFn → 𝕋 → Except String 𝕋) (bounds : SpaceEx.Bounds 𝕋)
    (c : SpaceEx.Condition 𝕋) : Except String (SpaceEx.Bounds 𝕋) := do
  match ← c.f.affineFloat elem with
  | some ([], k) =>
    if (if c.equality then !SpaceEx.same k zero else !(le k zero)) then
      throw "converter_issue: a condition holds nowhere: the initial set is empty"
    else pure bounds
  | some ([(v, a)], k) =>
    let at' := if SpaceEx.same k zero then zero else divUp (FloatOps.neg k) a
    let upper := if c.equality || !(le a zero) then
      some (((bounds v).2.map fun u => minimum u at').getD at') else (bounds v).2
    let lower := if c.equality || !(le zero a) then
      some (((bounds v).1.map fun l => maximum l at').getD at') else (bounds v).1
    pure (Function.update bounds v (lower, upper))
  | _ => pure bounds

/-- The bounds of all conditions. -/
def SpaceEx.boundsFloat (elem : ExprFn → 𝕋 → Except String 𝕋)
    (conds : List (SpaceEx.Condition 𝕋)) : Except String (SpaceEx.Bounds 𝕋) :=
  conds.foldlM (SpaceEx.boundFloat elem) fun _ => (none, none)

/-- The interval of the variables `wanted`: each needs a bound, and the bounds may not contradict
each other. -/
def SpaceEx.initialSetFloat (elem : ExprFn → 𝕋 → Except String 𝕋)
    (conds : List (SpaceEx.Condition 𝕋)) (wanted : List ℕ) :
    Except String (List (Option 𝕋 × Option 𝕋)) := do
  let bounds ← SpaceEx.boundsFloat elem conds
  wanted.mapM fun v =>
    match bounds v with
    | (none, none) => throw "converter_issue: 'initially' gives no bounds for a variable"
    | (some l, some u) =>
      if !(le l u) then throw "converter_issue: the bounds of a variable contradict each other"
      else pure (some l, some u)
    | b => pure b

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
