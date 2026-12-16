module

public import CORALean.Global.LinProg.HalfspaceRows
public import CORALean.Global.Float.FloatOps
public import CORALean.Global.Float.RatUp
public import CORALean.Global.StepOf

@[expose] public section

/-!
# CORA.cpp's normalization and first compaction of a polytope's rows, in its order

CORA.cpp's `priv_compact.cpp` on the host rows: the offsets made ±1 (equalities 1) by dividing the
row by `|b|` (`priv_normalize_offsets`), the rows made of length 1 by dividing by the root of the
sum of squares from zero (`priv_normalize_rows`, skipped where that length is 0 up to eps), the
equalities as two inequalities (`priv_equality_to_inequality`), the rows that are zero up to eps
dropped, or the set found empty where such a row has no solution (`priv_compact_zeros`), and a pair
of opposite rows made one equality (`priv_compact_to_equality`). Every closeness test is CORA.cpp's
`within_tol`: equal, or not infinite and the difference at most `tol` absolutely or relatively.

## Inputs
* `H` – the rows

## Output
* the rows, and for `compactZerosFloat` whether the set is empty; none without a machine root
-/

-- Authors:       Claude Opus 5.5
-- Written:       17-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]

namespace HalfspaceCompact


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- `std::abs`. -/
@[step_of HalfspaceRows.normalizeOffsetsFloat]
def step_abs (x : 𝕋) : 𝕋 := if le zero x then x else FloatOps.neg x

/-- `within_tol(a, b, tol)`: equal, else not infinite and `|a - b| ≤ tol` or
`|a - b| ≤ tol · fmin(|a|, |b|)`. -/
@[step_of HalfspaceRows.normalizeOffsetsFloat]
def step_withinTol (a b tol : 𝕋) : Bool :=
  let inf : 𝕋 := divUp one zero
  if le a b && le b a then true
  else if le inf (step_abs a) || le inf (step_abs b) then false
  else
    let d := step_abs (addUp a (FloatOps.neg b))
    let m := if ltStrict (step_abs b) (step_abs a) then step_abs b else step_abs a
    le d tol || le d (mulUp tol m)

/-- `eps`, `2^-52`. -/
@[step_of HalfspaceRows.normalizeOffsetsFloat]
def step_eps : 𝕋 := ratUp ((1 : ℚ) / 2 ^ 52)

/-- Zero up to eps. -/
@[step_of HalfspaceRows.normalizeOffsetsFloat]
def step_isZero (x : 𝕋) : Bool := step_withinTol x zero step_eps

/-- The row divided entry by entry. -/
@[step_of HalfspaceRows.normalizeOffsetsFloat]
def step_divide (row : Array 𝕋) (d : 𝕋) : Array 𝕋 := row.map (divUp · d)

/-- `x != 0`, the machine's. -/
@[step_of HalfspaceRows.normalizeOffsetsFloat]
def step_nonzero (x : 𝕋) : Bool := !(le x zero && le zero x)

/-- `priv_dot`: the products added in order, from zero. -/
@[step_of HalfspaceRows.normalizeOffsetsFloat]
def step_dot (a b : Array 𝕋) : 𝕋 :=
  (List.range a.size).foldl (fun s k => addUp s (mulUp (a.getD k zero) (b.getD k zero))) zero

/-- A zero row: every entry zero up to eps. -/
@[step_of HalfspaceRows.normalizeOffsetsFloat]
def step_zeroRow (a : Array 𝕋) : Bool := a.all step_isZero

/-- The rows and offsets kept where `keep` holds. -/
@[step_of HalfspaceRows.normalizeOffsetsFloat]
def step_select (A : Array (Array 𝕋)) (b : Array 𝕋) (keep : Array Bool) :
    Array (Array 𝕋) × Array 𝕋 :=
  let idx := (List.range A.size).filter (keep.getD · true)
  (idx.toArray.map (A.getD · #[]), idx.toArray.map (b.getD · zero))

end HalfspaceCompact

open HalfspaceCompact


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `priv_normalize_offsets`: an inequality divided by `|b|`, its offset `±1`; an equality divided
by `be`, its offset `1`; a zero offset stays. -/
def HalfspaceRows.normalizeOffsetsFloat (H : HalfspaceRows 𝕋) : HalfspaceRows 𝕋 :=
  let ineq := (List.range H.A.size).toArray.map fun i =>
    let a := H.A.getD i #[]
    let c := H.b.getD i zero
    if step_nonzero c then (step_divide a (step_abs c), if ltStrict zero c then one
      else FloatOps.neg one)
    else (a, c)
  let eq := (List.range H.Ae.size).toArray.map fun i =>
    let a := H.Ae.getD i #[]
    let c := H.be.getD i zero
    if step_nonzero c then (step_divide a c, one) else (a, c)
  { H with A := ineq.map (·.1), b := ineq.map (·.2), Ae := eq.map (·.1), be := eq.map (·.2) }

/-- `priv_normalize_rows`: a row of length not zero up to eps divided by its length, its offset
too; none without the machine's square root. -/
def HalfspaceRows.normalizeRowsFloat (H : HalfspaceRows 𝕋) : Option (HalfspaceRows 𝕋) := do
  let root ← sqrtUpOverride (𝕋 := 𝕋)
  let scale := fun (A : Array (Array 𝕋)) (b : Array 𝕋) => (List.range A.size).toArray.map fun i =>
    let a := A.getD i #[]
    let norm := root 20 (step_dot a a)
    if step_isZero norm then (a, b.getD i zero)
    else (step_divide a norm, divUp (b.getD i zero) norm)
  let ineq := scale H.A H.b
  let eq := scale H.Ae H.be
  pure { H with A := ineq.map (·.1), b := ineq.map (·.2), Ae := eq.map (·.1), be := eq.map (·.2) }

/-- `priv_equality_to_inequality`: the inequalities, then each equality as `a x ≤ b`, then each as
`-a x ≤ -b`. -/
def HalfspaceRows.equalityToInequalityFloat (H : HalfspaceRows 𝕋) :
    Array (Array 𝕋) × Array 𝕋 :=
  (H.A ++ H.Ae ++ H.Ae.map (·.map FloatOps.neg), H.b ++ H.be ++ H.be.map FloatOps.neg)

/-- `priv_compact_zeros`: empty (all rows cleared) if a zero row has no solution (`0 ≤ b` with
`b < 0` not within `tol` of 0, `0 = be` with `be` not within `tol` of 0), else the zero rows go. -/
def HalfspaceRows.compactZerosFloat (H : HalfspaceRows 𝕋) (tol : 𝕋) : HalfspaceRows 𝕋 × Bool :=
  -- 1. a zero row without a solution: the set is empty
  let badIneq := (List.range H.A.size).any fun i =>
    let c := H.b.getD i zero
    step_zeroRow (H.A.getD i #[]) && ltStrict c zero && !step_withinTol c zero tol
  let badEq := (List.range H.Ae.size).any fun i =>
    step_zeroRow (H.Ae.getD i #[]) && !step_withinTol (H.be.getD i zero) zero tol
  if badIneq || badEq then ({ H with A := #[], b := #[], Ae := #[], be := #[] }, true)
  else
    -- 2. the zero rows go
    let (A, b) := step_select H.A H.b (H.A.map fun a => !step_zeroRow a)
    let (Ae, be) := step_select H.Ae H.be (H.Ae.map fun a => !step_zeroRow a)
    ({ H with A, b, Ae, be }, false)

/-- `priv_compact_to_equality`: in order, a row not yet moved with rows `(a, c)` opposite to its own
up to `tol` (each entry of the sum within `tol` of 0) becomes an equality; those rows go. -/
def HalfspaceRows.compactToEqualityFloat (H : HalfspaceRows 𝕋) (tol : 𝕋) : HalfspaceRows 𝕋 :=
  let joined := (List.range H.A.size).toArray.map fun i => (H.A.getD i #[]).push (H.b.getD i zero)
  let (moved, Ae, be) := (List.range joined.size).foldl (fun (moved, Ae, be) i =>
    if moved.getD i false then (moved, Ae, be)
    else
      -- the rows opposite to row i, itself included
      let ji := joined.getD i #[]
      let opposite := joined.map fun jj => (List.range ji.size).all fun k =>
        step_withinTol (addUp (jj.getD k zero) (ji.getD k zero)) zero tol
      if opposite.any id then
        let moved := (List.range moved.size).toArray.map fun j =>
          moved.getD j false || opposite.getD j false || j == i
        (moved, Ae.push (H.A.getD i #[]), be.push (H.b.getD i zero))
      else (moved, Ae, be)) (Array.replicate joined.size false, H.Ae, H.be)
  let (A, b) := step_select H.A H.b (moved.map (!·))
  { H with A, b, Ae, be }

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
