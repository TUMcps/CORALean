module

public import CORALean.ContSet.ConZonotope.Float.ConZonotope
public import CORALean.ContSet.HPolytope.Float.HPolytope
public import CORALean.ContSet.Interval.Float.Operations.Basic
public import CORALean.ContSet.PolyZonotope.Float.Operations.Midpoint
public import CORALean.ContSet.PolyZonotope.Float.Operations.MidpointResidual

@[expose] public section

/-!
# CORA's `conZonotope(P, 'exact:supportFunc', B)` of a halfspace polytope

CORA's `priv_conZonotope_supportFunc`: the box `B` as `c + diag(r) β`, and one slack factor per
row holding `aᵢ x` between its least value `σᵢ` over the box and `bᵢ` (an equality row keeps
`σᵢ = bᵢ`). The result has equality rows only, and encloses `P ∩ B`. The rounding of the box's
center goes into the error box, that of the rows into their slack. At `nearest` every error is
zero and the entries are CORA's.

## Inputs
* `P` – polytope in halfspace form
* `B` – box, CORA's bounding box of `P`

## Output
* constrained zonotope with `n` box factors, then one factor per inequality and per equality row
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


/-- The least value of `a x` over the box, rounded down: per coordinate the smaller product. -/
def HPolytope.rowLow (a : Vec 𝕋 n) (B : Interval (Vec 𝕋 n)) : 𝕋 :=
  sumDown fun j => minimum (mulDown (a j) (B.inf j)) (mulDown (a j) (B.sup j))

/-- One row `aᵢ x ∈ [σ, b]` over the box factors and its own slack factor: the box entries `M`,
the slack entry `d`, the offset `b'` and what the three rounded off, against the center `c` whose
own error is at most `e`. -/
def HPolytope.rowBox (a r c e : Vec 𝕋 n) (σ b : 𝕋) : Vec 𝕋 n × 𝕋 × 𝕋 × 𝕋 :=
  let M : Vec 𝕋 n := fun j => mulDown (a j) (r j)
  let d := half (subDown σ b)
  let bv := subDown (half (addDown b σ)) (dotUp a c)
  let errM := sumUp fun j => subUp (mulUp (a j) (r j)) (M j)
  let errD := subUp (half (subUp σ b)) d
  let errB := subUp (subUp (half (addUp b σ)) (dotDown a c)) bv
  let errC := sumUp fun j => mulUp (absolute (a j)) (e j)
  (M, d, bv, addUp errM (addUp errD (addUp errB errC)))


-- =====================================  MAIN DEFINITION  ====================================== --

/-- CORA's `conZonotope(P)` from the box `B`. -/
def HPolytope.conZonotopeBox (P : HPolytope 𝕋 (Vec 𝕋 n)) (B : Interval (Vec 𝕋 n)) :
    ConZonotope 𝕋 (Vec 𝕋 n) :=
  -- the box as `c + diag(r) β`, and the error of the stored center
  let c := PolyZonotope.midpoint B.inf B.sup
  let r : Vec 𝕋 n := fun j => half (subUp (B.sup j) (B.inf j))
  let E := PolyZonotope.midpointResidual B.inf B.sup
  let e : Vec 𝕋 n := fun j => addUp (absolute (E.inf j)) (absolute (E.sup j))
  -- the rows, inequalities first: `σ` is the row's least value over the box, or its offset
  let row : Fin (P.m + P.me) → Vec 𝕋 n × 𝕋 × 𝕋 × 𝕋 :=
    Fin.append
      (fun i => HPolytope.rowBox (P.A i) r c e (HPolytope.rowLow (P.A i) B) (P.b i))
      (fun i => HPolytope.rowBox (P.Ae i) r c e (P.be i) (P.be i))
  -- generators `[diag(r), 0]`, constraints `[A diag(r), diag(d)]`
  { h := n + (P.m + P.me)
    c := c
    G := Fin.append (fun j i => if i = j then r j else zero) (fun _ _ => zero)
    P :=
      { m := 0
        A := Fin.elim0
        b := Fin.elim0
        me := P.m + P.me
        Ae := fun i => Fin.append (row i).1 (fun k => if k = i then (row i).2.1 else zero)
        be := fun i => (row i).2.2.1
        b_error := Fin.elim0
        be_error := fun i => (row i).2.2.2
        I_error := Interval.origin _ }
    I_error := E }

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
