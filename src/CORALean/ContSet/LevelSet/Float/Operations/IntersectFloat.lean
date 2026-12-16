module

public import CORALean.ContSet.Interval.Float.Operations.MulHi
public import CORALean.ContSet.Interval.Float.Operations.MulLo
public import CORALean.ContSet.Interval.Float.Operations.Power
public import CORALean.ContSet.PolyZonotope.Float.PolyZonotope
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `LevelSet.intersectFloat`: a level set `f(x) = 0` and a polynomial zonotope, in CORA.cpp's order

CORA.cpp's `LevelSet::intersect` (`intersect.cpp`, CORA's `and_`) over floats at nearest, its
intervals of two floats added, multiplied by the hull of the four corners and squared as CORA.cpp's
`ScalarInterval`. A set without extent is its point `c + Σ G` if `f` there is below `0` or within
`tol` of it. Else, on the box contracted to the level set, `f` is expanded to second order about
the center `m` with the Lagrange remainder `rem = Σᵢ 1/6 dᵢ (d' Tᵢ d)` and solved for the state of
the largest partial derivative: the dependent generators of the row `var` are the quadratic and
linear terms over `-f_var`, the other rows the radii. The box itself if `f_var = 0` or the error
`2 rad(rem + 1/2 d' H d)` exceeds `2 r_var`.

## Inputs
* `point` – whether the set has no extent
* `c₀` – its center
* `gens` – its dependent generators
* `g` – `f` at its point
* `tol` – the tolerance of `0`
* `box` – the box contracted to the level set, none if empty
* `f` – `f` at the center of the box
* `grad` – the gradient there
* `hess` – the Hessian there
* `third` – the third derivatives `∂ₖ H_ab` over the box, as `[k][a][b]`

## Output
* none if empty, the box, or the polynomial zonotope that holds the intersection (before CORA.cpp's
  constructor, which drops zero generators and adds equal exponents)
-/

-- Authors:       Claude Opus 5.5
-- Written:       16-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The sum of two intervals of floats, bound by bound. -/
@[step_of LevelSet.intersectFloat]
def LevelSet.step_add (a b : 𝕋 × 𝕋) : 𝕋 × 𝕋 := (addDown a.1 b.1, addUp a.2 b.2)

/-- The product of two intervals: the hull of the four corner products. -/
@[step_of LevelSet.intersectFloat]
def LevelSet.step_times (a b : 𝕋 × 𝕋) : 𝕋 × 𝕋 :=
  (Interval.mulLo a.1 a.2 b.1 b.2, Interval.mulHi a.1 a.2 b.1 b.2)

/-- The square of an interval, `0` at the lower end if it holds `0`. -/
@[step_of LevelSet.intersectFloat]
def LevelSet.step_square (a : 𝕋 × 𝕋) : 𝕋 × 𝕋 :=
  let I := Interval.power (n := 1) ⟨fun _ => a.1, fun _ => a.2⟩ 2
  (I.inf 0, I.sup 0)

/-- `x' Q x` for `x` in the intervals `d`, the cross terms of each row summed first. -/
@[step_of LevelSet.intersectFloat]
def LevelSet.step_quad (Q : Fin n → Fin n → 𝕋 × 𝕋) (d : Fin n → 𝕋 × 𝕋) : 𝕋 × 𝕋 :=
  (List.finRange n).foldl (fun res k =>
    let cross := ((List.finRange n).filter (k < ·)).foldl (fun cr l =>
      LevelSet.step_add cr (LevelSet.step_times (LevelSet.step_add (Q k l) (Q l k)) (d l)))
      (zero, zero)
    LevelSet.step_add res (LevelSet.step_add (LevelSet.step_times (Q k k)
      (LevelSet.step_square (d k))) (LevelSet.step_times cross (d k)))) (zero, zero)

/-- The center `0.5 (lo + hi)` and the radius `0.5 (hi - lo)` of an interval. -/
@[step_of LevelSet.intersectFloat]
def LevelSet.step_mid (a : 𝕋 × 𝕋) : 𝕋 × 𝕋 :=
  (mulUp (half one) (addUp a.1 a.2), mulUp (half one) (subUp a.2 a.1))

/-- The index of the first largest absolute value. -/
@[step_of LevelSet.intersectFloat]
def LevelSet.step_largest (v : Fin n → 𝕋) : ℕ :=
  ((List.finRange n).foldl (fun m i => match m with
    | none => some i
    | some j => if ltStrict (absolute (v j)) (absolute (v i)) then some i else some j)
    none).elim 0 (·.val)

/-- The quadratic exponents `αᵢ²`, then `αᵢ αⱼ` for `j > i`, per `i`, as exponent vectors. -/
@[step_of LevelSet.intersectFloat]
def LevelSet.step_quadExponents (n : ℕ) : List (List ℕ) :=
  (List.range n).flatMap fun i => (List.range n).filterMap fun j =>
    if j = i then some ((List.range n).map fun k => if k = i then 2 else 0)
    else if i < j then some ((List.range n).map fun k => if k = i ∨ k = j then 1 else 0)
    else none


-- =====================================  MAIN DEFINITION  ====================================== --

def LevelSet.intersectFloat (point : Bool) (c₀ : Vec 𝕋 n) (gens : List (Vec 𝕋 n)) (g tol : 𝕋)
    (box : Option (Vec 𝕋 n × Vec 𝕋 n)) (f : 𝕋) (grad : Vec 𝕋 n) (hess : Mat 𝕋 n n)
    (third : Fin n → Fin n → Fin n → 𝕋 × 𝕋) :
    Option ((Vec 𝕋 n × Vec 𝕋 n) ⊕ PolyZonotope (Vec 𝕋 n)) :=
  -- 1. a set with no extent: its point, if f there is below 0 or within the tolerance of 0
  if point then
    let c : Vec 𝕋 n := fun i =>
      addUp (c₀ i) (sumUp fun j : Fin gens.length => (gens.get j) i)
    if ltStrict g zero || le (absolute g) tol then
      some (.inr ⟨0, 0, 0, c, Fin.elim0, Fin.elim0, Fin.elim0, ⟨fun _ => zero, fun _ => zero⟩⟩)
    else none
  else
  -- 2-3. the box contracted to the level set, nothing without one
  box.map fun (lo, hi) =>
    -- 4. the center, the radius and the deviations
    let m : Vec 𝕋 n := fun i => (LevelSet.step_mid (lo i, hi i)).1
    let r : Vec 𝕋 n := fun i => (LevelSet.step_mid (lo i, hi i)).2
    let dev : Fin n → 𝕋 × 𝕋 := fun i => (subUp (lo i) (m i), subUp (hi i) (m i))
    let var := LevelSet.step_largest grad
    let gv := if h : var < n then grad ⟨var, h⟩ else zero
    let rv := if h : var < n then r ⟨var, h⟩ else zero
    -- the Lagrange remainder and the error of the expansion
    let sixth : 𝕋 := divUp one (addUp (addUp (addUp one one) (addUp one one)) (addUp one one))
    let rem := (List.finRange n).foldl (fun rem i => LevelSet.step_add rem
      (LevelSet.step_times (LevelSet.step_times (sixth, sixth) (dev i))
        (LevelSet.step_quad (third i) dev))) (zero, zero)
    let quad := LevelSet.step_quad (fun i j => (hess i j, hess i j)) dev
    let total := LevelSet.step_add rem (LevelSet.step_times (half one, half one) quad)
    let two : 𝕋 := addUp one one
    -- 5. a flat or coarse expansion: the box
    if (le gv zero && le zero gv) || ltStrict (mulUp two rv) (mulUp two (LevelSet.step_mid total).2)
    then .inl (lo, hi)
    else
      -- 6. the terms of the row var: quadratic, then linear in the other states, times -1/2
      let H (i j : ℕ) : 𝕋 := if h : i < n ∧ j < n then hess ⟨i, h.1⟩ ⟨j, h.2⟩ else zero
      let R (i : ℕ) : 𝕋 := if h : i < n then r ⟨i, h⟩ else zero
      let quadTerms := (List.range n).flatMap fun i => (List.range n).filterMap fun j =>
        if j = i then some (mulUp (mulUp (R i) (R i)) (H i i))
        else if i < j then some (mulUp (mulUp (R i) (R j)) (addUp (H i j) (H j i))) else none
      let others := (List.range n).filter (· ≠ var)
      let gVar := quadTerms.map (fun t => neg (mulUp (half one) t)) ++
        others.map fun i => neg (mulUp (if h : i < n then grad ⟨i, h⟩ else zero) (R i))
      let unit (i : ℕ) : List ℕ := (List.range n).map fun k => if k = i then 1 else 0
      let E := LevelSet.step_quadExponents n ++ others.map unit ++ others.map unit
      -- the generators: the terms over f_var in the row var, the radii of the other rows
      let G := gVar.map (fun t => fun i : Fin n => if i.val = var then divUp t gv else zero) ++
        others.map fun o => fun i : Fin n => if i.val = o then R o else zero
      -- the center solved for the state var, the remainder's radius independent
      let cv := divUp (addUp (subUp (neg f) (LevelSet.step_mid rem).1)
        (mulUp gv (if h : var < n then m ⟨var, h⟩ else zero))) gv
      .inr ⟨n, G.length, 1, fun i => if i.val = var then cv else m i,
        fun l => G.getD l.val fun _ => zero, fun k l => (E.getD l.val []).getD k.val 0,
        fun _ i => if i.val = var then divUp (LevelSet.step_mid rem).2 gv else zero,
        ⟨fun _ => zero, fun _ => zero⟩⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
