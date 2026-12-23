module

public import CORALean.ContSet.ConZonotope.Float.ConZonotope
public import CORALean.ContSet.HPolytope.Float.Operations.Basic
public import CORALean.ContSet.HPolytope.Float.Operations.PadLeft
public import CORALean.ContSet.HPolytope.Float.Operations.StackRows
public import CORALean.ContSet.Interval.Float.Operations.Magnitude
public import CORALean.Global.LinProg.Certify.Operations.CertifyAffine
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `ConZonotope.intersectHPolytopeFactors`: a polytope's rows with a factor each

CORA's `aux_and_conZonotope` as it stands: the equalities `Ae (c + G β) = be` become rows on the
factors, and an inequality `aᵀ x ≤ b` the row `aᵀ G β + s (lb - b) / 2 = (b + lb) / 2 - aᵀ c` with a
new factor `s`, where `[lb, b]` holds `aᵀ x` on the result. The bound `lb` is that of the linear
program over the factors after the equalities, its answer checked in exact arithmetic
(`LinProg.certifyAffine`); without one it is the bound of the box. `lb > b` proves the intersection
empty. CORA's rows have no slack; here a row's slack holds what rounding and the error boxes cost,
and the program leaves the rows out if one has a slack.

## Inputs
* `cZ` – float constrained zonotope
* `P` – halfspace polytope

## Output
* the points of `cZ` that lie in `P`, outer; none if there are none
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n q : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- What the error box `I` can add to `aᵀ x`, on either side. -/
@[step_of ConZonotope.intersectHPolytopeFactors]
def ConZonotope.step_boxReach (a : Vec 𝕋 n) (I : Interval (Vec 𝕋 n)) : 𝕋 :=
  sumUp fun j => mulUp (absolute (a j)) (I.magnitude j)

/-- What carrying a row onto the factors rounds off. -/
@[step_of ConZonotope.intersectHPolytopeFactors]
def ConZonotope.step_carryGap (cZ : ConZonotope 𝕋 (Vec 𝕋 n)) (a : Vec 𝕋 n) : 𝕋 :=
  sumUp fun j => subUp (dotUp a (cZ.G j)) (dotDown a (cZ.G j))

/-- What a row of `P` can be off at the nominal point of a common point: its slack, the boxes. -/
@[step_of ConZonotope.intersectHPolytopeFactors]
def ConZonotope.step_rowReach (cZ : ConZonotope 𝕋 (Vec 𝕋 n)) (P : HPolytope 𝕋 (Vec 𝕋 n))
    (a : Vec 𝕋 n) (slack : 𝕋) : 𝕋 :=
  addUp (absolute slack) (addUp (ConZonotope.step_boxReach a cZ.I_error)
    (ConZonotope.step_boxReach a P.I_error))

/-- The equality rows of `P` as rows on the factors. Not the polytope's work (data): its rows are
carried by the center and the generators, and the slack is what that rounds off. -/
@[step_of ConZonotope.intersectHPolytopeFactors]
def ConZonotope.step_withEqualities (cZ : ConZonotope 𝕋 (Vec 𝕋 n))
    (P : HPolytope 𝕋 (Vec 𝕋 n)) : ConZonotope 𝕋 (Vec 𝕋 n) :=
  let rhs : Vec 𝕋 P.me := fun i => subDown (P.be i) (dotUp (P.Ae i) cZ.c)          -- be - Ae c
  { cZ with P := cZ.P.stackRows { HPolytope.eqs (fun i j => dotDown (P.Ae i) (cZ.G j)) rhs with
      be_error := fun i => addUp (cZ.step_rowReach P (P.Ae i) (P.be_error i))
        (addUp (subUp (subUp (P.be i) (dotDown (P.Ae i) cZ.c)) (rhs i))
          (cZ.step_carryGap (P.Ae i))) } }

/-- The program of the factors: the rows of `Q`, every factor in `[-1, 1]`. -/
@[step_of ConZonotope.intersectHPolytopeFactors]
def ConZonotope.step_factorProgram {h : ℕ} (Q : HPolytope 𝕋 (Vec 𝕋 h)) : LinProg 𝕋 :=
  { n := h, f := #[],
    Aineq := Array.ofFn fun k : Fin (Q.m * h) =>
      Q.A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2,
    bineq := Array.ofFn Q.b,
    Aeq := Array.ofFn fun k : Fin (Q.me * h) =>
      Q.Ae (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2,
    beq := Array.ofFn Q.be,
    lb := Array.replicate h (neg one), ub := Array.replicate h one }

/-- The rows `aᵢᵀ x ≤ bᵢ`, each with a new factor for its range `[lbᵢ, bᵢ]`. Not the polytope's work
(data): the same carrying, with a factor per row. -/
@[step_of ConZonotope.intersectHPolytopeFactors]
def ConZonotope.step_withCuts (cZ : ConZonotope 𝕋 (Vec 𝕋 n)) (P : HPolytope 𝕋 (Vec 𝕋 n))
    (lb : Vec 𝕋 P.m) : ConZonotope 𝕋 (Vec 𝕋 n) :=
  let slope : Vec 𝕋 P.m := fun i => half (subDown (lb i) (P.b i))                -- (lb - b) / 2
  let rhs : Vec 𝕋 P.m := fun i =>                                         -- (b + lb) / 2 - aᵀ c
    subDown (half (addDown (P.b i) (lb i))) (dotUp (P.A i) cZ.c)
  { h := cZ.h + P.m
    c := cZ.c
    G := Fin.append cZ.G fun _ _ => zero
    P := (cZ.P.padLeft P.m).stackRows { HPolytope.eqs (fun i => Fin.append
        (fun j => dotDown (P.A i) (cZ.G j)) fun l => if l = i then slope i else zero) rhs with
      be_error := fun i => addUp (cZ.step_rowReach P (P.A i) (P.b_error i))
        (addUp (addUp (cZ.step_carryGap (P.A i)) (subUp (half (subUp (lb i) (P.b i))) (slope i)))
          (subUp (subUp (half (addUp (P.b i) (lb i))) (dotDown (P.A i) cZ.c)) (rhs i))) }
    I_error := cZ.I_error }

variable [SoundFloatArithmetic 𝕋] [ToRat 𝕋]

/-- The rows that hold exactly: all of them, or none where a slack is not zero. -/
@[step_of ConZonotope.intersectHPolytopeFactors]
def ConZonotope.step_exactRows {h : ℕ} (Q : HPolytope 𝕋 (Vec 𝕋 h)) : HPolytope 𝕋 (Vec 𝕋 h) :=
  if ((List.finRange Q.m).all fun i => (ToRat.toRat (Q.b_error i) = 0 : Bool)) &&
      (List.finRange Q.me).all fun i => (ToRat.toRat (Q.be_error i) = 0 : Bool) then Q
  else HPolytope.eqs (q := 0) (fun i => i.elim0) fun i => i.elim0

/-- The checked minimum of `aᵀ (c + G β)` over the factors: whether no factors exist, and a lower
bound, that of the box of the factors where the program proves none. -/
@[step_of ConZonotope.intersectHPolytopeFactors]
def ConZonotope.step_lowerBound (cZ : ConZonotope 𝕋 (Vec 𝕋 n)) (a : Vec 𝕋 n) : Bool × 𝕋 :=
  let d := Array.ofFn a
  let box := subDown (dotDown a cZ.c)
    (sumUp fun j => maximum (absolute (dotDown a (cZ.G j))) (absolute (dotUp a (cZ.G j))))
  match (ConZonotope.step_factorProgram (ConZonotope.step_exactRows cZ.P)).certifyAffine
      (Array.ofFn fun i => Array.ofFn fun j => cZ.G j i) (Array.ofFn cZ.c) [d, d.map neg] with
  | .ok (r :: _) => (r.2.empty, r.2.lower.getD box)
  | _ => (false, box)


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `cZ ∩ P`, none where the intersection is proved empty. Not the polytope's work (data): the
bounds of its rows over the set. -/
def ConZonotope.intersectHPolytopeFactors (cZ : ConZonotope 𝕋 (Vec 𝕋 n))
    (P : HPolytope 𝕋 (Vec 𝕋 n)) : Option (ConZonotope 𝕋 (Vec 𝕋 n)) :=
  let E := cZ.step_withEqualities P                                     -- the set in Ae x = be
  let low := Vector.ofFn fun i : Fin P.m => E.step_lowerBound (P.A i)   -- per row over that set
  if (List.finRange P.m).any fun i => low[i].1 ||
      ltStrict (addUp (P.b i) (E.step_rowReach P (P.A i) (P.b_error i))) low[i].2 then none
  else some (E.step_withCuts P fun i => minimum low[i].2 (P.b i))

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
