module

public import CORALean.Global.LinProg.Certify.Operations.WithBoundRows
public import CORALean.Global.LinProg.LinprogFloat
public import CORALean.Global.Float.RatUp

@[expose] public section

/-!
# What the solver's answer proves: a certificate check in exact arithmetic

`linprogFloat` is not trusted: its answer is checked over ℚ (`ToRat`) and only what the check proves
is kept. A lower bound comes from the multipliers by weak duality with the bounds of the variables,
`cᵀx ≥ -yᵀbineq - zᵀbeq + Σⱼ min rⱼxⱼ`, `r = c + Aineqᵀy + Aeqᵀz` (`y` clamped at `0`), which needs
no exactly feasible multipliers; a column whose `rⱼ` has no bound to pay it is first repaired to
`rⱼ = 0` over ℚ, on the solver's rows or one more. A point is kept if it is exactly feasible, its
cost rounded up; emptiness is a positive lower bound for the cost `0` of a phase-1 program (Farkas).
A rational becomes a scalar by checked candidates, the last cut to 53 bits (met at nearest too); a
NaN or an infinity of the wrong side is none (`certifyExact_rounded`).

## Inputs
* `lp` – the program
* `costs` – the costs, `n` entries or none each

## Output
* each cost with its certificate, or the error the solver raises

A cost is the hint the solver gets, the exact cost and the exact offset the check takes, so that
the only rounding of the answer is outward. `certify` and `certifyAffine` are its two uses.
-/

-- Authors:       Claude Opus 5.5
-- Written:       21-December-2026
-- Last update:   21-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]

namespace LinProg


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The residual `rⱼ = qⱼ + Σᵢ max(yᵢ, 0) Aineqᵢⱼ + Σₖ zₖ Aeqₖⱼ` of column `j` of the exact cost
`q`, exactly. -/
@[step_of certifyExact]
def step_residual (lp : LinProg 𝕋) (q : ℕ → ℚ) (y z : Array ℚ) (j : ℕ) : ℚ :=
  q j +
    (∑ i : Fin lp.rowsIneq, max (y.getD i 0) 0 * ToRat.toRat (lp.ineqAt i j)) +
    ∑ k : Fin lp.rowsEq, z.getD k 0 * ToRat.toRat (lp.eqAt k j)

/-- The least `r xⱼ` over the bounds of variable `j`, none if there is none. -/
@[step_of certifyExact]
def step_columnMin (lp : LinProg 𝕋) (r : ℚ) (j : ℕ) : Option ℚ :=
  if r = 0 then some 0
  else if 0 < r then (lp.lowerAt j).map fun l => r * ToRat.toRat l
  else (lp.upperAt j).map fun u => r * ToRat.toRat u

/-- The lower bound `-yᵀbineq - zᵀbeq + Σⱼ min rⱼxⱼ` of the cost `q`, none if a column has no
minimum. -/
@[step_of certifyExact]
def step_dualValue (lp : LinProg 𝕋) (q : ℕ → ℚ) (y z : Array ℚ) : Option ℚ :=
  let term := fun j : Fin lp.n => lp.step_columnMin (lp.step_residual q y z j) j
  if (List.finRange lp.n).all fun j => (term j).isSome then
    some (-(∑ i : Fin lp.rowsIneq, max (y.getD i 0) 0 * ToRat.toRat (lp.bineq.getD i zero)) -
      (∑ k : Fin lp.rowsEq, z.getD k 0 * ToRat.toRat (lp.beq.getD k zero)) +
      ∑ j : Fin lp.n, (term j).getD 0)
  else none

/-- `q > 0` cut to 53 significant bits, down or `up`: `⌊q 2ᵏ⌋ / 2ᵏ` or `⌈q 2ᵏ⌉ / 2ᵏ` with
`2⁵² ≤ q 2ᵏ < 2⁵³`. A binary64 number where it is in range, so `ratUp` meets it exactly even where
every operation rounds to nearest. -/
@[step_of certifyExact]
def step_cut53 (q : ℚ) (up : Bool) : ℚ :=
  -- `2ᵉ⁻¹ < q < 2ᵉ⁺¹` from the bit lengths of the numerator and the denominator
  let e : ℤ := (q.num.toNat.log2 : ℤ) - (q.den.log2 : ℤ)
  let k : ℤ := if q * (2 : ℚ) ^ (52 - e) < (2 : ℚ) ^ (52 : ℕ) then 53 - e else 52 - e
  let s : ℚ := q * (2 : ℚ) ^ k
  ((if up then ⌈s⌉ else ⌊s⌋ : ℤ) : ℚ) / (2 : ℚ) ^ k

/-- Whether `v` may stand for a bound from below (`down`) or above: not a NaN, and not the infinity
of the other side, both of which `toRat` reads as finite numbers. `divUp one zero` is `+∞` where
the scalar has one, and not positive where it has none. -/
@[step_of certifyExact]
def step_isCandidate (down : Bool) (v : 𝕋) : Bool :=
  let inf : 𝕋 := divUp one zero
  !ToRat.isNaN v && !(ltStrict zero inf && if down then le inf v else le v (neg inf))

/-- A scalar at most `q`: the first candidate that is (`q` itself where it is a scalar, else one
below it; last `q` cut down to 53 bits, which a round-to-nearest scalar meets). -/
@[step_of certifyExact]
def step_roundDownChecked (q : ℚ) : Option 𝕋 :=
  let candidates : List 𝕋 := if q < 0 then [neg (ratUp (-q)), neg (ratUp (step_cut53 (-q) true))]
    else if q = 0 then [zero]
    else [ratUp q, divDown one (ratUp q⁻¹), ratUp (step_cut53 q false)]
  candidates.find? fun v => step_isCandidate true v && decide (ToRat.toRat v ≤ q)

/-- A scalar at least `q`: the first candidate that is (`q` itself where it is a scalar, else one
above it; last `q` cut up to 53 bits, which a round-to-nearest scalar meets). -/
@[step_of certifyExact]
def step_roundUpChecked (q : ℚ) : Option 𝕋 :=
  let candidates : List 𝕋 := if 0 < q then [ratUp q, ratUp (step_cut53 q true)]
    else if q = 0 then [zero]
    else [neg (ratUp (-q)), neg (divDown one (ratUp (-q)⁻¹)), neg (ratUp (step_cut53 (-q) false))]
  candidates.find? fun v => step_isCandidate false v && decide (q ≤ ToRat.toRat v)

/-- Whether `p` is a point of the program, exactly: `n` entries, every row and every bound. -/
@[step_of certifyExact]
def step_isFeasiblePoint (lp : LinProg 𝕋) (p : Array 𝕋) : Bool :=
  let x := fun j : Fin lp.n => ToRat.toRat (p.getD j zero)
  p.size == lp.n &&
  (List.finRange lp.rowsIneq).all (fun i => decide
    (∑ j : Fin lp.n, ToRat.toRat (lp.ineqAt i j) * x j ≤ ToRat.toRat (lp.bineq.getD i zero))) &&
  (List.finRange lp.rowsEq).all (fun i => decide
    (∑ j : Fin lp.n, ToRat.toRat (lp.eqAt i j) * x j = ToRat.toRat (lp.beq.getD i zero))) &&
  (List.finRange lp.n).all fun j =>
    (match lp.lowerAt j with | some l => decide (ToRat.toRat l ≤ x j) | none => true) &&
    (match lp.upperAt j with | some u => decide (x j ≤ ToRat.toRat u) | none => true)

/-- The cost `q` at the point `p`, exactly. -/
@[step_of certifyExact]
def step_costAt (lp : LinProg 𝕋) (q : ℕ → ℚ) (p : Array 𝕋) : ℚ :=
  ∑ j : Fin lp.n, q j * ToRat.toRat (p.getD j zero)

/-- A solution of `M δ = t` over ℚ (`M` by rows, `cols` unknowns), the free unknowns zero; none if
the system has none. Gauss-Jordan elimination, untrusted. -/
@[step_of certifyExact]
def step_solveQ (M : Array (Array ℚ)) (t : Array ℚ) (cols : ℕ) : Option (Array ℚ) := Id.run do
  -- the augmented rows, reduced column by column
  let mut rows : Array (Array ℚ) := (List.range M.size).toArray.map fun i =>
    ((List.range cols).toArray.map fun c => (M.getD i #[]).getD c 0).push (t.getD i 0)
  let mut pivots : Array (ℕ × ℕ) := #[]
  for c in List.range cols do
    let r := pivots.size
    match (List.range rows.size).find? (fun k => r ≤ k && (rows.getD k #[]).getD c 0 != 0) with
    | none => pure ()
    | some p =>
      rows := rows.swapIfInBounds r p
      let pr := rows.getD r #[]
      let pr := pr.map (· / pr.getD c 1)
      rows := rows.mapIdx fun i row =>
        if i = r then pr else
          let f := row.getD c 0
          if f = 0 then row else (row.zip pr).map fun (a, b) => a - f * b
      pivots := pivots.push (r, c)
  -- consistent only if every row left without a pivot reads `0 = 0`
  if (List.range rows.size).any (fun i => pivots.size ≤ i && (rows.getD i #[]).getD cols 0 != 0)
  then return none
  return some (pivots.foldl (fun δ (i, c) => δ.set! c ((rows.getD i #[]).getD cols 0))
    (Array.replicate cols 0))

/-- The multipliers `y` (clamped at `0`) on the rows `act` and `z` moved so that the residual is
zero on the columns not bounded on both sides (else on those without a minimum); none where the
system has no solution. Untrusted. -/
@[step_of certifyExact]
def step_repairOn (lp : LinProg 𝕋) (q : ℕ → ℚ) (y z : Array ℚ) (act : List ℕ) :
    Option (Array ℚ × Array ℚ) :=
  -- the system of the columns `cols` on the rows `act` and the equalities
  let solve := fun (cols : List ℕ) => step_solveQ
    (cols.toArray.map fun j => (act.toArray.map fun i => ToRat.toRat (lp.ineqAt i j)) ++
      (List.range lp.rowsEq).toArray.map fun k => ToRat.toRat (lp.eqAt k j))
    (cols.toArray.map fun j => -lp.step_residual q y z j) (act.length + lp.rowsEq)
  -- the columns without a minimum, and those that may lose it
  let bad := (List.range lp.n).filter fun j =>
    (lp.step_columnMin (lp.step_residual q y z j) j).isNone
  let open_ := (List.range lp.n).filter fun j => (lp.lowerAt j).isNone || (lp.upperAt j).isNone
  ((solve open_).orElse fun _ => solve bad).map fun δ =>
    ((List.range act.length).foldl (fun y a => y.modify (act.getD a 0) (· + δ.getD a 0)) y,
      z.mapIdx fun k zk => zk + δ.getD (act.length + k) 0)

/-- Whether a column of the residual of `y`, `z` has no minimum. -/
@[step_of certifyExact]
def step_hasBadColumn (lp : LinProg 𝕋) (q : ℕ → ℚ) (y z : Array ℚ) : Bool :=
  (List.range lp.n).any fun j => (lp.step_columnMin (lp.step_residual q y z j) j).isNone

/-- Per column `j` without a minimum, the row outside `act` whose entry has the sign of `-rⱼ` and
the largest magnitude (the first of equal ones), if any: a facet the solver's basis left out. -/
@[step_of certifyExact]
def step_extraRows (lp : LinProg 𝕋) (q : ℕ → ℚ) (y z : Array ℚ) (act : List ℕ) : List ℕ :=
  (List.range lp.n).foldl (fun picks j =>
    let r := lp.step_residual q y z j
    if (lp.step_columnMin r j).isSome then picks else
      let cands := (List.range lp.rowsIneq).filter fun i =>
        !act.contains i && !picks.contains i && 0 < -r * ToRat.toRat (lp.ineqAt i j)
      match cands.foldl (fun best i => match best with
          | none => some i
          | some b => if |ToRat.toRat (lp.ineqAt b j)| < |ToRat.toRat (lp.ineqAt i j)|
              then some i else some b) none with
      | some i => picks ++ [i]
      | none => picks) []

/-- The multipliers `y` (clamped at `0`) and `z` repaired on the solver's rows, else with the first
extra row that leaves every column a minimum (a degenerate basis), else `step_extraRows`. -/
@[step_of certifyExact]
def step_repair (lp : LinProg 𝕋) (q : ℕ → ℚ) (y z : Array ℚ) : Array ℚ × Array ℚ :=
  let y : Array ℚ := (List.range lp.rowsIneq).toArray.map fun i => max (y.getD i 0) 0
  let z : Array ℚ := (List.range lp.rowsEq).toArray.map fun k => z.getD k 0
  -- the rows the multipliers use
  let act := (List.range lp.rowsIneq).filter fun i => 0 < y.getD i 0
  let good := fun (m : Array ℚ × Array ℚ) => !lp.step_hasBadColumn q m.1 m.2
  if good (y, z) then (y, z) else
    let first := (lp.step_repairOn q y z act).getD (y, z)
    if good first then first else
      -- one more row of the facets the basis left out, then a row per column
      let single := ((List.range lp.rowsIneq).filter fun i => !act.contains i).findSome? fun i =>
        (lp.step_repairOn q y z (act ++ [i])).filter good
      match single with
      | some m => m
      | none => (lp.step_repairOn q y z (act ++ lp.step_extraRows q y z act)).getD first

/-- The phase-1 program: minimize `Σ u + Σ v + Σ w ≥ 0` over `Aineq x - u ≤ bineq`,
`Aeq x + v - w = beq` and the bounds of `x`, the bounds as rows after the rows of `lp`. Its
multipliers of `lp`'s rows are a Farkas certificate. -/
@[step_of certifyExact]
def step_farkasProgram (lp : LinProg 𝕋) : LinProg 𝕋 :=
  let n := lp.n
  let s := lp.rowsIneq + 2 * lp.rowsEq
  let unit := fun (k : ℕ) (a : 𝕋) => (Array.replicate s zero).set! k a
  let F : LinProg 𝕋 :=
    { n := n + s, f := Array.replicate n zero ++ Array.replicate s one,
      Aineq := (List.range lp.rowsIneq).foldl (fun A i =>
        A ++ (List.range n).toArray.map (lp.ineqAt i) ++ unit i (neg one)) #[],
      bineq := (List.range lp.rowsIneq).toArray.map fun i => lp.bineq.getD i zero,
      Aeq := (List.range lp.rowsEq).foldl (fun A k =>
        A ++ (List.range n).toArray.map (lp.eqAt k) ++
          (unit (lp.rowsIneq + k) one).set! (lp.rowsIneq + lp.rowsEq + k) (neg one)) #[],
      beq := (List.range lp.rowsEq).toArray.map fun k => lp.beq.getD k zero, lb := #[], ub := #[] }
  F.withBoundRows ((List.range n).toArray.map lp.lowerAt ++ Array.replicate s (some zero))
    ((List.range n).toArray.map lp.upperAt)

/-- Whether the feasible set is proved empty: the multipliers of `step_farkasProgram`, repaired,
give the cost `0` a positive lower bound. -/
@[step_of certifyExact]
def step_certifyEmpty (lp : LinProg 𝕋) : Bool :=
  let F := lp.step_farkasProgram
  match linprogFloat F [F.f] with
  | .ok [r] =>
    if r.status = .optimal then
      let (y, z) := lp.step_repair (fun _ => 0) (r.dualIneq.map ToRat.toRat)
        (r.dualEq.map ToRat.toRat)
      match lp.step_dualValue (fun _ => 0) y z with
      | some v => decide (0 < v)
      | none => false
    else false
  | _ => false

/-- What the solver's result `r` proves of the function `o + qᵀx`, with the emptiness `empty`
found before. -/
@[step_of certifyExact]
def step_certifyCost (lp : LinProg 𝕋) (q : ℕ → ℚ) (o : ℚ) (r : Option (LinProgResult 𝕋))
    (empty : Bool) : LinProgCertificate 𝕋 :=
  match r with
  | some r =>
    if r.status = .optimal then
      let (y, z) := lp.step_repair q (r.dualIneq.map ToRat.toRat) (r.dualEq.map ToRat.toRat)
      let point := if lp.step_isFeasiblePoint r.x then some r.x else none
      { lower := (lp.step_dualValue q y z).bind fun v => step_roundDownChecked (o + v),
        upper := point.bind fun p => step_roundUpChecked (o + lp.step_costAt q p), point, empty }
    else { lower := none, upper := none, point := none, empty }
  | none => { lower := none, upper := none, point := none, empty }


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `linprogFloat` on the hints of the costs, each answer checked against its exact cost and offset:
the costs with their certificates, or the error the solver raises. -/
def certifyExact (lp : LinProg 𝕋) (costs : List (Array 𝕋 × (ℕ → ℚ) × ℚ)) :
    Except String (List ((Array 𝕋 × (ℕ → ℚ) × ℚ) × LinProgCertificate 𝕋)) := do
  -- 1. the solver's answers, for the rounded costs
  let rs ← linprogFloat lp (costs.map (·.1))
  -- 2. a Farkas certificate, sought only where the solver found no point
  let empty := rs.any (·.status == .infeasible) && lp.step_certifyEmpty
  -- 3. each answer checked
  pure (costs.zipIdx.map fun (c, k) => (c, lp.step_certifyCost c.2.1 c.2.2 rs[k]? empty))

end LinProg

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
