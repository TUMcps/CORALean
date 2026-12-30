module

public import CORALean.Specification.FourValuedSignal.Operations.And
public import CORALean.Specification.FourValuedSignal.Operations.Or
public import CORALean.Specification.FourValuedSignal.Operations.UntilHalfOpen
public import CORALean.Specification.OnlineAnalyzerNode.OnlineAnalyzerNode

@[expose] public section

/-!
# The signal a node derives from its children

`sig = combine(obj,childNodes)` of `onlineAnalyzerNode.m` (private): the negation, conjunction,
disjunction or half-open until of the children's signals. The until asks `phi` on `[t, t')`, at `t`
too; CORA asks it on `(t, t')`. A leaf, a wrong number of children and a failed `toBoolSignal()`
are `none`. Real-only, a specification: it reads real time exactly; rounded:
`OnlineAnalyzerNode.combineFloat`.

## Inputs
* `n` – node
* `childNodes` – the node's children

## Output
* the signal derived from the children, or none for a leaf
-/

-- Authors:       Claude Sonnet 5.5
-- Written:       15-October-2026
-- Last update:   30-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

variable {A : Type}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `sig = combine(obj,childNodes)`. -/
noncomputable def OnlineAnalyzerNode.combine (n : OnlineAnalyzerNode ℝ A)
    (childNodes : List (OnlineAnalyzerNode ℝ A)) : Option (FourValuedSignal ℝ) :=
  match n.kind with
  -- only non-leaf nodes support combine
  | .true | .false | .ap => none
  -- sig = ~childNodes(1).signal
  | .not => match childNodes with
    | [c] => some c.signal.not
    | _ => none
  -- sig = childNodes(1).signal.and_(childNodes.signal)
  | .and => if childNodes = [] then none
    else FourValuedSignal.and_ (fun k : Fin childNodes.length => (childNodes.get k).signal)
  -- sig = childNodes(1).signal.or_(childNodes.signal)
  | .or => if childNodes = [] then none
    else FourValuedSignal.or_ (fun k : Fin childNodes.length => (childNodes.get k).signal)
  -- the half-open until of childNodes(1).signal and childNodes(2).signal over obj.interval
  | .until => match childNodes, n.interval with
    | [c1, c2], some I => c1.signal.untilHalfOpen I c2.signal
    | _, _ => none

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
