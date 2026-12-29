module

public import CORALean.Global.Float.Interfaces
public import CORALean.Global.StepOf
public import CORALean.NN.Definitions.VnnLibProperty
public import Mathlib.Algebra.Order.Field.Rat

@[expose] public section

/-!
# The property of a VNN-LIB file

CORA's `vnnlib2cora`: a VNN-LIB text of version 1.0 or 2.0 as cases, each an interval of the inputs
with the union of polytopes of the unsafe outputs, in the order and rounding of CORA.cpp's reader.
The text becomes tokens and trees; each comparison one or two linear constraints; the conjunction of
the assertions is multiplied out, and conjuncts of the same inputs become one case. Refused are
products of variables, constraints that mix inputs and outputs, an empty interval, an input without
a bound, and numbers that are not decimal (`inf`, hexadecimal).

## Inputs
* `ofRat` – rounds a decimal number
* `text` – the text of the file
* `n` – number of inputs, `none` for that declared
* `m` – number of outputs, `none` for that declared

## Output
* the property, or why the text is refused
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The character separates atoms. -/
@[step_of VnnLib.parse]
def VnnLib.step_isSpace (c : Char) : Bool := c == ' ' || c == '\n' || c == '\r' || c == '\t'

/-- One character; the tokens are collected in reverse. -/
@[step_of VnnLib.parse]
def VnnLib.step_lexStep (s : VnnLib.LexState × List VnnLib.Token) (c : Char) :
    VnnLib.LexState × List VnnLib.Token :=
  let start (out : List VnnLib.Token) : VnnLib.LexState × List VnnLib.Token :=
    if c == ';' then (.comment, out) else if VnnLib.step_isSpace c then (.outside, out)
    else if c == '(' then (.outside, .opened :: out)
    else if c == ')' then (.outside, .closed :: out)
    else (.inAtom [c] (if c == '[' then 1 else if c == ']' then -1 else 0), out)
  match s.1 with
  | .comment => (if c == '\n' then .outside else .comment, s.2)
  | .outside => start s.2
  | .inAtom cs depth =>
    if depth == 0 && (c == '(' || c == ')' || c == ';' || VnnLib.step_isSpace c) then
      start (.atom (String.ofList cs.reverse) :: s.2)
    else (.inAtom (c :: cs) (depth + if c == '[' then 1 else if c == ']' then -1 else 0), s.2)

/-- The tokens of a text. -/
@[step_of VnnLib.parse]
def VnnLib.step_tokens (text : String) : List VnnLib.Token :=
  match text.toList.foldl VnnLib.step_lexStep (.outside, []) with
  | (.inAtom cs _, out) => (.atom (String.ofList cs.reverse) :: out).reverse
  | (_, out) => out.reverse

/-- The trees of the tokens: the finished ones and the open lists, both in reverse. -/
@[step_of VnnLib.parse]
def VnnLib.step_trees : List VnnLib.Token → List VnnLib.Tree → List (List VnnLib.Tree) →
    Except String (List VnnLib.Tree)
  | [], out, [] => pure out.reverse
  | [], _, _ :: _ => throw "mismatched parentheses"
  | .opened :: ts, out, stack => VnnLib.step_trees ts out ([] :: stack)
  | .closed :: _, _, [] => throw "mismatched parentheses"
  | .closed :: ts, out, [l] => VnnLib.step_trees ts (.list l.reverse :: out) []
  | .closed :: ts, out, l :: k :: stack =>
    VnnLib.step_trees ts out ((.list l.reverse :: k) :: stack)
  | .atom s :: ts, out, [] => VnnLib.step_trees ts (.atom s :: out) []
  | .atom s :: ts, out, l :: stack => VnnLib.step_trees ts out ((.atom s :: l) :: stack)

/-- The number of a list of digits. -/
@[step_of VnnLib.parse]
def VnnLib.step_digits (cs : List Char) : Option ℕ :=
  if cs.all Char.isDigit then some (cs.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0)
  else none

/-- A sign in front: whether it is a minus, and the rest. -/
@[step_of VnnLib.parse]
def VnnLib.step_sign : List Char → Bool × List Char
  | '-' :: cs => (true, cs)
  | '+' :: cs => (false, cs)
  | cs => (false, cs)

/-- A decimal number `[sign] digits [. digits] [e [sign] digits]`. -/
@[step_of VnnLib.parse]
def VnnLib.step_decimal (s : String) : Option ℚ := do
  let (minus, cs) := VnnLib.step_sign s.toList
  let (mantissa, tail) := cs.span fun c => c != 'e' && c != 'E'
  let (whole, point) := mantissa.span (· != '.')
  let frac := point.drop 1
  if whole.isEmpty && frac.isEmpty then none
  let w ← VnnLib.step_digits (whole ++ frac)
  let e : ℤ ← match tail with
    | [] => some 0
    | _ :: es =>
      let (m, ds) := VnnLib.step_sign es
      if ds.isEmpty then none else (VnnLib.step_digits ds).map fun k => if m then -(k : ℤ) else k
  let v : ℚ := w * (10 : ℚ) ^ (e - frac.length)
  pure (if minus then -v else v)

/-- The numbers of `[1, 5]` or `0,3`. -/
@[step_of VnnLib.parse]
def VnnLib.step_naturals (cs : List Char) : Option (List ℕ) :=
  let sep (c : Char) : Bool := c == '[' || c == ']' || c == ',' || c == ' '
  ((cs.splitOnP sep).filter fun d => !d.isEmpty).mapM VnnLib.step_digits

/-- The variable that an atom names: `X_i` and `Y_i` in version 1.0, `name[i,j]` in version 2.0. -/
@[step_of VnnLib.parse]
def VnnLib.Declarations.step_variable? (d : VnnLib.Declarations) (s : String) : Option (Bool × ℕ) :=
  if d.version = 1 then
    match s.toList with
    | 'X' :: '_' :: cs => match VnnLib.step_naturals cs with
      | some [i] => some (false, i)
      | _ => none
    | 'Y' :: '_' :: cs => match VnnLib.step_naturals cs with
      | some [i] => some (true, i)
      | _ => none
    | _ => none
  else do
    let (name, index) := s.toList.span (· != '[')
    let v ← d.names.find? fun v => v.name == String.ofList name
    let is ← VnnLib.step_naturals index
    if is.length = v.shape.length && (is.zip v.shape).all fun p => p.1 < p.2 then
      some (v.output, v.offset + (is.zip v.shape).foldl (fun k p => k * p.2 + p.1) 0)
    else none

/-- The reading of the atoms after the declarations; `ofRat` rounds a decimal number. -/
@[step_of VnnLib.parse]
def VnnLib.Declarations.step_reading (ofRat : ℚ → Option 𝕋) (d : VnnLib.Declarations) :
    VnnLib.Reading 𝕋 :=
  ⟨fun s => (VnnLib.step_decimal s).bind ofRat, d.step_variable?⟩

/-- One more variable. -/
@[step_of VnnLib.parse]
def VnnLib.step_declareVariable (d : VnnLib.Declarations) (net : VnnLib.Network) (output : Bool)
    (name : String) (shape : List ℕ) : VnnLib.Declarations × VnnLib.Network :=
  let v : VnnLib.Variable := ⟨name, output, if output then d.outputs else d.inputs, shape⟩
  ({ d with inputs := if output then d.inputs else d.inputs + shape.prod,
            outputs := if output then d.outputs + shape.prod else d.outputs,
            names := v :: d.names },
    { net with declared := net.declared ++ [v] })

/-- One part of a network's declaration. -/
@[step_of VnnLib.parse]
def VnnLib.step_declare (s : VnnLib.Declarations × VnnLib.Network) :
    VnnLib.Tree → Except String (VnnLib.Declarations × VnnLib.Network)
  | .list (.atom "equal-to" :: .atom n :: _) => pure (s.1, { s.2 with equalTo := n })
  | .list (.atom "isometric-to" :: .atom n :: _) => pure (s.1, { s.2 with isomorphicTo := n })
  | .list (.atom "isomorphic-to" :: .atom n :: _) => pure (s.1, { s.2 with isomorphicTo := n })
  | .list (.atom "declare-hidden" :: _) => throw "networks with hidden variables are not supported"
  | .list [.atom kind, .atom n, _] =>
    if kind == "declare-input" || kind == "declare-output" then
      pure (VnnLib.step_declareVariable s.1 s.2 (kind == "declare-output") n [])
    else throw "cannot read a declaration"
  | .list (.atom kind :: .atom n :: _ :: .atom shape :: _) =>
    if kind == "declare-input" || kind == "declare-output" then
      match VnnLib.step_naturals shape.toList with
      | some ns => pure (VnnLib.step_declareVariable s.1 s.2 (kind == "declare-output") n ns)
      | none => throw "no index or shape"
    else throw "cannot read a declaration"
  | _ => throw "cannot read a declaration"

/-- The declarations, and each assertion with what was declared before it. -/
@[step_of VnnLib.parse]
def VnnLib.step_scan :
    List VnnLib.Tree → VnnLib.Declarations → List (VnnLib.Declarations × VnnLib.Tree) →
      Except String (VnnLib.Declarations × List (VnnLib.Declarations × VnnLib.Tree))
  | [], d, out => pure (d, out)
  | .list (.atom "vnnlib-version" :: v :: _) :: ts, d, out =>
    VnnLib.step_scan ts { d with version := match v with
      | .atom "<2.0>" => 2
      | _ => 1 } out
  | .list (.atom "declare-network" :: .atom name :: parts) :: ts, d, out => do
    let (d', net) ← parts.foldlM VnnLib.step_declare (d, ({ name := name } : VnnLib.Network))
    VnnLib.step_scan ts { d' with networks := d'.networks ++ [net] } out
  | .list (.atom "declare-const" :: .atom s :: _) :: ts, d, out => do
    match d.step_variable? s with
    | some (true, i) => VnnLib.step_scan ts { d with outputs := max d.outputs (i + 1) } out
    | some (false, i) => VnnLib.step_scan ts { d with inputs := max d.inputs (i + 1) } out
    | none => throw s!"no declared variable: {s}"
  | .list [.atom "assert", t] :: ts, d, out => VnnLib.step_scan ts d (out ++ [(d, t)])
  | _ :: _, _, _ => throw "cannot parse a statement"

/-- The declarations and the assertions of a text. -/
@[step_of VnnLib.parse]
def VnnLib.step_read (text : String) :
    Except String (VnnLib.Declarations × List (VnnLib.Declarations × VnnLib.Tree)) := do
  VnnLib.step_scan (← VnnLib.step_trees (VnnLib.step_tokens text) [] []) {} []

/-- `f` times the product of the forms, added to `out`; `v` is the factor that is no constant. -/
@[step_of VnnLib.parse]
def VnnLib.Linear.step_product (f : 𝕋) (out : VnnLib.Linear 𝕋) (v : Option (VnnLib.Linear 𝕋)) :
    List (VnnLib.Linear 𝕋) → Except String (VnnLib.Linear 𝕋)
  | [] => match v with
    | none => pure ⟨out.terms, addUp out.constant f⟩
    | some w => pure ⟨out.terms ++ w.terms.map fun t => (t.1, mulUp f t.2),
        addUp out.constant (mulUp f w.constant)⟩
  | p :: ps =>
    if p.terms.isEmpty then VnnLib.Linear.step_product (mulUp f p.constant) out v ps
    else if v.isSome then throw "a nonlinear constraint (a product of variables)"
    else VnnLib.Linear.step_product f out (some p) ps

mutual

/-- `f` times the term, added to `out`. -/
@[step_of VnnLib.parse]
def VnnLib.Tree.step_linear (R : VnnLib.Reading 𝕋) :
    VnnLib.Tree → 𝕋 → VnnLib.Linear 𝕋 → Except String (VnnLib.Linear 𝕋)
  | .atom s, f, out => match R.num s with
    | some v => pure ⟨out.terms, addUp out.constant (mulUp f v)⟩
    | none => match R.var s with
      | some x => pure ⟨out.terms ++ [(x, f)], out.constant⟩
      | none => throw s!"no declared variable: {s}"
  | .list (.atom "*" :: ts), f, out => do
    VnnLib.Linear.step_product f out none (← VnnLib.Tree.step_linears R ts)
  | .list (.atom "+" :: t :: ts), f, out => do
    VnnLib.Tree.step_linearSum R ts f (← t.step_linear R f out)
  | .list [.atom "-", t], f, out => t.step_linear R (neg f) out
  | .list (.atom "-" :: t :: ts), f, out => do
    VnnLib.Tree.step_linearSum R ts (neg f) (← t.step_linear R f out)
  | .list _, _, _ => throw "a nonlinear constraint"

/-- `f` times each of the terms, added to `out`. -/
@[step_of VnnLib.parse]
def VnnLib.Tree.step_linearSum (R : VnnLib.Reading 𝕋) :
    List VnnLib.Tree → 𝕋 → VnnLib.Linear 𝕋 → Except String (VnnLib.Linear 𝕋)
  | [], _, out => pure out
  | t :: ts, f, out => do
    VnnLib.Tree.step_linearSum R ts f (← t.step_linear R f out)

/-- The form of each term. -/
@[step_of VnnLib.parse]
def VnnLib.Tree.step_linears (R : VnnLib.Reading 𝕋) :
    List VnnLib.Tree → Except String (List (VnnLib.Linear 𝕋))
  | [] => pure []
  | t :: ts => do pure ((← t.step_linear R one ⟨[], zero⟩) :: (← VnnLib.Tree.step_linears R ts))
end

/-- Neighbours of the same variable are added, from the left. -/
@[step_of VnnLib.parse]
def VnnLib.step_mergeRow : List (ℕ × 𝕋) → List (ℕ × 𝕋)
  | [] => []
  | [t] => [t]
  | t :: u :: ts =>
    if t.1 = u.1 then VnnLib.step_mergeRow ((t.1, addUp t.2 u.2) :: ts)
    else t :: VnnLib.step_mergeRow (u :: ts)
termination_by l => l.length

/-- The number is zero. -/
@[step_of VnnLib.parse]
def VnnLib.step_isZero (a : 𝕋) : Bool := FloatOps.le a zero && FloatOps.le zero a

/-- The constraint `form ≤ 0`: the terms by variable, equal variables added, zeros dropped. -/
@[step_of VnnLib.parse]
def VnnLib.Linear.step_atom (L : VnnLib.Linear 𝕋) : Except String (VnnLib.Atom 𝕋) :=
  match L.terms with
  | [] => throw "a constraint without a variable"
  | t :: ts =>
    if ts.all fun u => u.1.1 == t.1.1 then
      let sorted := (L.terms.map fun u => (u.1.2, u.2)).mergeSort fun u v => u.1 ≤ v.1
      let row := (VnnLib.step_mergeRow sorted).filter fun u => !VnnLib.step_isZero u.2
      pure ⟨t.1.1, row, L.constant⟩
    else throw "a constraint that mixes inputs and outputs"

/-- The constraints of a comparison: `lhs - rhs ≤ 0`, its negative, or both. -/
@[step_of VnnLib.parse]
def VnnLib.step_comparison (R : VnnLib.Reading 𝕋) (op : String) (a b : VnnLib.Tree) :
    Except String (List (VnnLib.Atom 𝕋)) :=
  let side (f : 𝕋) := do (← b.step_linear R (neg f) (← a.step_linear R f ⟨[], zero⟩)).step_atom
  match op with
  | "<=" | "<" => do pure [← side one]
  | ">=" | ">" => do pure [← side (neg one)]
  | "==" => do pure [← side one, ← side (neg one)]
  | _ => throw s!"cannot take the comparison {op}"

mutual

/-- The disjunctive normal form of a formula: a union of intersections, those of the first
operand outermost. -/
@[step_of VnnLib.parse]
def VnnLib.Tree.step_dnf (R : VnnLib.Reading 𝕋) :
    VnnLib.Tree → Except String (VnnLib.Conjuncts 𝕋)
  | .list (.atom "and" :: ts) => VnnLib.Tree.step_dnfAll R ts
  | .list (.atom "or" :: ts) => VnnLib.Tree.step_dnfAny R ts
  | .list [.atom op, a, b] => do pure [← VnnLib.step_comparison R op a b]
  | _ => throw "cannot read an assertion"

/-- The conjunction of the formulas. -/
@[step_of VnnLib.parse]
def VnnLib.Tree.step_dnfAll (R : VnnLib.Reading 𝕋) :
    List VnnLib.Tree → Except String (VnnLib.Conjuncts 𝕋)
  | [] => pure [[]]
  | t :: ts => do
    let p ← t.step_dnf R
    let q ← VnnLib.Tree.step_dnfAll R ts
    pure (p.flatMap fun c => q.map (c ++ ·))

/-- The disjunction of the formulas. -/
@[step_of VnnLib.parse]
def VnnLib.Tree.step_dnfAny (R : VnnLib.Reading 𝕋) :
    List VnnLib.Tree → Except String (VnnLib.Conjuncts 𝕋)
  | [] => pure []
  | t :: ts => do pure ((← t.step_dnf R) ++ (← VnnLib.Tree.step_dnfAny R ts))
end

/-- The case and the rows of its polytope with one more constraint: a row of the outputs, a bound of
one input, or a relation of inputs. -/
@[step_of VnnLib.parse]
def VnnLib.Case.step_add (n m : ℕ) (c : VnnLib.Filling 𝕋) (a : VnnLib.Atom 𝕋) :
    Except String (VnnLib.Filling 𝕋) :=
  if a.row.any fun t => (if a.output then m else n) ≤ t.1 then
    throw "the property names more inputs or outputs than the network has"
  else if a.output then pure (c.1, c.2 ++ [(a.row, addUp zero (neg a.constant))])
  else match a.row with
    | [(i, s)] =>
      let bound := addUp zero (neg (divUp a.constant s))
      if VnnLib.step_isZero s then throw "a coefficient that is zero"
      else if FloatOps.le s zero then
        let lo := c.1.lo.modify i fun v => some (v.elim bound fun w => FloatOps.maximum w bound)
        pure ({ c.1 with lo := lo }, c.2)
      else
        let hi := c.1.hi.modify i fun v => some (v.elim bound fun w => FloatOps.minimum w bound)
        pure ({ c.1 with hi := hi }, c.2)
    | _ => pure ({ c.1 with relations := c.1.relations ++ [a] }, c.2)

/-- The constraints one after the other. -/
@[step_of VnnLib.parse]
def VnnLib.Case.step_addAll (n m : ℕ) :
    VnnLib.Filling 𝕋 → List (VnnLib.Atom 𝕋) → Except String (VnnLib.Filling 𝕋)
  | c, [] => pure c
  | c, a :: as => do VnnLib.Case.step_addAll n m (← VnnLib.Case.step_add n m c a) as

/-- The numbers are equal. -/
@[step_of VnnLib.parse]
def VnnLib.step_same (a b : 𝕋) : Bool := FloatOps.le a b && FloatOps.le b a

/-- The lists have the same length and equal entries. -/
@[step_of VnnLib.parse]
def VnnLib.step_sameList {α : Type} (eq : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | a :: as, b :: bs => eq a b && VnnLib.step_sameList eq as bs
  | _, _ => false

/-- The bounds are equal. -/
@[step_of VnnLib.parse]
def VnnLib.step_sameBound : Option 𝕋 → Option 𝕋 → Bool
  | none, none => true
  | some a, some b => VnnLib.step_same a b
  | _, _ => false

/-- The cases have the same interval and the same relations. -/
@[step_of VnnLib.parse]
def VnnLib.Case.step_sameSet (c d : VnnLib.Case 𝕋) : Bool :=
  VnnLib.step_sameList VnnLib.step_sameBound c.lo d.lo &&
    VnnLib.step_sameList VnnLib.step_sameBound c.hi d.hi &&
    VnnLib.step_sameList (fun a b =>
      VnnLib.step_sameList (fun s t => s.1 == t.1 && VnnLib.step_same s.2 t.2) a.row b.row
        && VnnLib.step_same a.constant b.constant) c.relations d.relations

/-- The polytope `p` goes to the first case of the same inputs as `c`, else `c` is a new case. -/
@[step_of VnnLib.parse]
def VnnLib.step_insert (c : VnnLib.Case 𝕋) (p : VnnLib.Rows 𝕋) :
    List (VnnLib.Case 𝕋) → List (VnnLib.Case 𝕋)
  | [] => [{ c with polytopes := [p] }]
  | d :: ds => if d.step_sameSet c then { d with polytopes := d.polytopes ++ [p] } :: ds
    else d :: VnnLib.step_insert c p ds

/-- The cases of the conjuncts, those of the same inputs joined. `intervals` (version 1.0)
refuses relations. -/
@[step_of VnnLib.parse]
def VnnLib.step_casesOf (intervals : Bool) (n m : ℕ) :
    VnnLib.Conjuncts 𝕋 → List (VnnLib.Case 𝕋) → Except String (List (VnnLib.Case 𝕋))
  | [], out => pure out
  | c :: cs, out => do
    let d ← VnnLib.Case.step_addAll n m
      (⟨List.replicate n none, List.replicate n none, [], []⟩, []) c
    if (d.1.lo.zip d.1.hi).any fun b => match b with
      | (some l, some h) => !FloatOps.le l h
      | _ => false then throw "the range of an input is empty"
    if intervals && !d.1.relations.isEmpty then throw "input constraints of 1.0 must be intervals"
    if d.1.relations.isEmpty && (d.1.lo ++ d.1.hi).any Option.isNone then
      throw "an input is unbounded"
    VnnLib.step_casesOf intervals n m cs (VnnLib.step_insert d.1 d.2 out)

/-- The conjunction of the assertions, multiplied out. -/
@[step_of VnnLib.parse]
def VnnLib.step_conjuncts (ofRat : ℚ → Option 𝕋) : List (VnnLib.Declarations × VnnLib.Tree) →
    Except String (VnnLib.Conjuncts 𝕋)
  | [] => pure [[]]
  | s :: ss => do
    let p ← s.2.step_dnf (s.1.step_reading ofRat)
    let q ← VnnLib.step_conjuncts ofRat ss
    pure (p.flatMap fun c => q.map (c ++ ·))


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The property of a text, with the sizes given or else those declared. -/
def VnnLib.parse (ofRat : ℚ → Option 𝕋) (text : String) (n m : Option ℕ) :
    Except String (VnnLib.Property 𝕋) := do
  let (d, assertions) ← VnnLib.step_read text
  if d.version = 2 && (n.any (· != d.inputs) || m.any (· != d.outputs)) then
    throw "the sizes are not those of the network"
  let n := n.getD d.inputs
  let m := m.getD d.outputs
  let cases ← VnnLib.step_casesOf (d.version == 1) n m (← VnnLib.step_conjuncts ofRat assertions) []
  pure ⟨d.version, n, m, cases, d.networks⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
