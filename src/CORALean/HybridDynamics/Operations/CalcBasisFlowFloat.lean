module

public import CORALean.Global.Float.Sqrt
public import CORALean.Global.StepOf
public import CORALean.ContSet.Zonotope.Float.Zonotope

@[expose] public section

/-!
# `Location.calcBasisFlowFloat`

CORA's `@location/calcBasis.m` at `options.enclose{i} = 'flow'` for a linear flow `ẋ = A x + u`: the
Gram-Schmidt basis of the flow at the mean of the sets' centers, moved onto a hyperplane guard, so
that the first axis follows the flow. The other axes come from the unit vectors but the one that
the flow points to the most. In CORA.cpp's order of operations. The columns are orthonormal up to
rounding only, and nothing about that is assumed (`Location.zonoGirardMemberFloat` adds the defect).

## Inputs
* `p` – steps of the square root where the format has none of its own
* `A` – the flow's matrix
* `u` – the center of its input
* `R` – reach sets that meet the guard
* `hyp` – the hyperplane guard's normal and offset, none for another guard

## Output
* orthonormal basis, up to rounding, the flow's direction first; none where the flow vanishes
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float CORALean.Float.FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The mean of the centers of the sets. -/
@[step_of Location.calcBasisFlowFloat]
def Location.step_flowCenter (R : List (Zonotope (Vec 𝕋 n))) : Vec 𝕋 n := fun i =>
  divUp (sumUp fun k : Fin R.length => (R.get k).c i) (nsmulUp R.length one)

/-- The point `c` moved onto the hyperplane `{x | nvᵀ x = d}`: `(c - a (aᵀ c)) + a (d / |nv|)` at
the unit normal `a`. -/
@[step_of Location.calcBasisFlowFloat]
def Location.step_flowOnto (sq : 𝕋 → 𝕋) (c nv : Vec 𝕋 n) (d : 𝕋) : Vec 𝕋 n :=
  let l := sq (sumUp fun k => mulUp (nv k) (nv k))
  let a := Vector.ofFn fun i => divUp (nv i) l
  let w := dotUp (fun i => a.get i) c
  let d := divUp d l
  fun i => addUp (subUp (c i) (mulUp (a.get i) w)) (mulUp (a.get i) d)

/-- The columns that Gram-Schmidt starts from: `a`, then the axes but the one that `a` points to the
most. -/
@[step_of Location.calcBasisFlowFloat]
def Location.step_flowAxes (a : Array 𝕋) : List (Array 𝕋) :=
  let entry := fun i => absolute (a.getD i FloatOps.zero)
  let skip := (List.range a.size).foldl
    (fun s i => if ltStrict (entry s) (entry i) then i else s) 0
  a :: ((List.range a.size).filter (· ≠ skip)).map fun i =>
    Array.ofFn fun j : Fin a.size => if j.val = i then one else FloatOps.zero

/-- The dot product of two columns, summed from the first entry. -/
@[step_of Location.calcBasisFlowFloat]
def Location.step_flowDot (a b : Array 𝕋) : 𝕋 :=
  (a.zip b).foldl (fun acc xy => addUp acc (mulUp xy.1 xy.2)) FloatOps.zero

/-- Classical Gram-Schmidt: each column less its parts along the earlier ones, then unit. -/
@[step_of Location.calcBasisFlowFloat]
def Location.step_flowOrthonormal (sq : 𝕋 → 𝕋) (B : List (Array 𝕋)) : List (Array 𝕋) :=
  B.foldl (fun Q b =>
    let v := Q.foldl (fun v q =>
      let r := Location.step_flowDot q b
      (v.zip q).map fun xy => subUp xy.1 (mulUp r xy.2)) b
    let l := sq (Location.step_flowDot v v)
    Q ++ [v.map fun x => divUp x l]) []


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The `'flow'` basis at the sets `R` meeting the guard. -/
def Location.calcBasisFlowFloat (p : ℕ) (A : Mat 𝕋 n n) (u : Vec 𝕋 n)
    (R : List (Zonotope (Vec 𝕋 n))) (hyp : Option (Vec 𝕋 n × 𝕋)) : Option (Mat 𝕋 n n) :=
  let sq := sqrtUp p
  -- 1. the mean center, on the hyperplane if the guard is one
  let m := Vector.ofFn (Location.step_flowCenter R)
  let c := Vector.ofFn (match hyp with
    | none => fun i => m.get i
    | some (nv, d) => Location.step_flowOnto sq (fun i => m.get i) nv d)
  -- 2. the direction of the flow there
  let f := Vector.ofFn fun i => addUp (dotUp (A i) fun j => c.get j) (u i)
  let s := sumUp fun i => mulUp (f.get i) (f.get i)
  if ltStrict FloatOps.zero s then
    let l := sq s
    -- 3. the Gram-Schmidt basis of it
    let Q := (Location.step_flowOrthonormal sq (Location.step_flowAxes
      (f.map fun x => divUp x l).toArray)).toArray
    some fun r k => (Q.getD k.val #[]).getD r.val FloatOps.zero
  else none

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
