module

public import CORALean.HybridDynamics.Operations.LevelSetTightenDomain
public import CORALean.ContSet.PolyZonotope.Float.Operations.Construct
public import CORALean.ContSet.PolyZonotope.Float.Operations.NonzeroIndepGens
public import CORALean.ContSet.Conversion.Float.Operations.PolyZonotope_to_Interval
public import CORALean.ContDynamics.NonlinearSys.Operations.DynExprDiff
public import CORALean.ContSet.Interval.Float.Operations.Basic

@[expose] public section

/-!
# `LevelSet.intersectSoundFloat`: a level set `f(x) = 0` and a polynomial zonotope, with its errors

CORA.cpp's steps (`intersectFloat`) with every rounding charged, `f` a tree. The box of the set is
contracted (`tightenDomainFloat`); about its midpoint `m`, `f` is expanded to second order with
the third-order Lagrange remainder, the symbolic derivatives (`DynExpr.diff`) in outward rounded
intervals, and solved for the state `var` of largest partial derivative. A coefficient is the lower
end of its interval; its width and the center's radius go into row `var`'s independent generator,
the other rows are `mᵢ + rᵢ αᵢ` covering the box. The box itself where a tree is not certified
regular, the partial not certified nonzero or the expansion coarser than the box.

## Inputs
* `p` – tuning of the elementary functions
* `k` – Newton steps of `pi`
* `steps` – Newton steps of the roots
* `f` – tree of the constraint `f(x) = 0`
* `tol` – tolerance of a point
* `order` – column order of CORA's constructor
* `S` – polynomial zonotope

## Output
* none if empty, else the box or the polynomial zonotope that holds the intersection
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The range of a tree over the box, its interval extension; a level set has no input. -/
@[step_of LevelSet.intersectSoundFloat]
def LevelSet.step_rangeOf (p : ℕ) (B : Interval (Vec 𝕋 n)) (e : DynExpr 𝕋) :
    Interval (Vec 𝕋 1) :=
  e.encloseFloat p B (Interval.point Fin.elim0 : Interval (Vec 𝕋 0))

/-- The center `0.5 (lo + hi)` and the radius `0.5 (hi - lo)` of an interval. -/
@[step_of LevelSet.intersectSoundFloat]
def LevelSet.step_middle (a : 𝕋 × 𝕋) : 𝕋 × 𝕋 :=
  (mulUp (half one) (addUp a.1 a.2), mulUp (half one) (subUp a.2 a.1))

/-- The index of the first largest absolute value. -/
@[step_of LevelSet.intersectSoundFloat]
def LevelSet.step_argmax (v : Fin n → 𝕋) : ℕ :=
  ((List.finRange n).foldl (fun m i => match m with
    | none => some i
    | some j => if ltStrict (absolute (v j)) (absolute (v i)) then some i else some j)
    none).elim 0 (·.val)

/-- `6` from below and from above. -/
@[step_of LevelSet.intersectSoundFloat]
def LevelSet.step_six : 𝕋 × 𝕋 :=
  (addDown (addDown (addDown one one) (addDown one one)) (addDown one one),
    addUp (addUp (addUp one one) (addUp one one)) (addUp one one))

/-- The point box of one scalar. -/
@[step_of LevelSet.intersectSoundFloat]
def LevelSet.step_pt (a : 𝕋) : Interval (Vec 𝕋 1) := ⟨fun _ => a, fun _ => a⟩

/-- `x' Q x` for `x` in the intervals `d`, the cross terms of each row summed first. -/
@[step_of LevelSet.intersectSoundFloat]
def LevelSet.step_quadI (Q : Fin n → Fin n → Interval (Vec 𝕋 1))
    (d : Fin n → Interval (Vec 𝕋 1)) : Interval (Vec 𝕋 1) :=
  (List.finRange n).foldl (fun res k =>
    let cross := ((List.finRange n).filter (k < ·)).foldl (fun cr l =>
      Interval.plus cr (Interval.times (Interval.plus (Q k l) (Q l k)) (d l)))
      (LevelSet.step_pt zero)
    Interval.plus res (Interval.plus (Interval.times (Q k k) (Interval.power (d k) 2))
      (Interval.times cross (d k)))) (LevelSet.step_pt zero)

/-- Every tree of `f` up to the third derivative is certified regular on the box. -/
@[step_of LevelSet.intersectSoundFloat]
def LevelSet.step_regular (p : ℕ) (f : DynExpr 𝕋) (B : Interval (Vec 𝕋 n)) : Bool :=
  let ok := fun (e : DynExpr 𝕋) =>
    e.isRegularCheck p B (Interval.point Fin.elim0 : Interval (Vec 𝕋 0))
  ok f && (List.finRange n).all fun v => ok (f.diff n v)
    && (List.finRange n).all fun w => ok ((f.diff n v).diff n w)
      && (List.finRange n).all fun u => ok (((f.diff n v).diff n w).diff n u)

/-- The midpoint of the box, kept in it. -/
@[step_of LevelSet.intersectSoundFloat]
def LevelSet.step_center (B : Interval (Vec 𝕋 n)) : Vec 𝕋 n := fun i =>
  maximum (B.inf i) (minimum (B.sup i) (LevelSet.step_middle (B.inf i, B.sup i)).1)

/-- The radius about `m` that covers the box. -/
@[step_of LevelSet.intersectSoundFloat]
def LevelSet.step_reach (B : Interval (Vec 𝕋 n)) (m : Vec 𝕋 n) : Vec 𝕋 n := fun i =>
  maximum (subUp (m i) (B.inf i)) (subUp (B.sup i) (m i))

/-- The deviations `x - m` of the box, rounded outward. -/
@[step_of LevelSet.intersectSoundFloat]
def LevelSet.step_dev (B : Interval (Vec 𝕋 n)) (m : Vec 𝕋 n) : Fin n → Interval (Vec 𝕋 1) :=
  fun i => ⟨fun _ => subDown (B.inf i) (m i), fun _ => subUp (B.sup i) (m i)⟩

/-- The value, gradient and Hessian ranges at the point `m`. -/
@[step_of LevelSet.intersectSoundFloat]
def LevelSet.step_value (p : ℕ) (m : Vec 𝕋 n) (e : DynExpr 𝕋) : Interval (Vec 𝕋 1) :=
  LevelSet.step_rangeOf p (Interval.point m) e

/-- The Lagrange remainder `Σᵤ 1/6 dᵤ (d' Tᵤ d)`, `Tᵤ` the Hessian's derivative by `xᵤ` over
the box. -/
@[step_of LevelSet.intersectSoundFloat]
def LevelSet.step_remainder (p : ℕ) (f : DynExpr 𝕋) (B : Interval (Vec 𝕋 n))
    (d : Fin n → Interval (Vec 𝕋 1)) : Interval (Vec 𝕋 1) :=
  let sixth : Interval (Vec 𝕋 1) :=
    ⟨fun _ => divDown one (LevelSet.step_six (𝕋 := 𝕋)).2, fun _ => divUp one LevelSet.step_six.1⟩
  (List.finRange n).foldl (fun rem u => Interval.plus rem
    (Interval.times (Interval.times sixth (d u)) (LevelSet.step_quadI
      (fun v w => LevelSet.step_rangeOf p B (((f.diff n v).diff n w).diff n u)) d)))
    (LevelSet.step_pt zero)

/-- What the stored coefficients leave of `f`: the errors of the value, the gradient and the
Hessian at `m` over the box, and the remainder. -/
@[step_of LevelSet.intersectSoundFloat]
def LevelSet.step_left (p : ℕ) (f : DynExpr 𝕋) (B : Interval (Vec 𝕋 n)) (m : Vec 𝕋 n)
    (d : Fin n → Interval (Vec 𝕋 1)) : Interval (Vec 𝕋 1) :=
  let F := LevelSet.step_value p m f
  let G := fun v : Fin n => LevelSet.step_value p m (f.diff n v)
  let H := fun v w : Fin n => LevelSet.step_value p m ((f.diff n v).diff n w)
  let value := Interval.minus F (LevelSet.step_pt (F.inf 0))
  let slope := (List.finRange n).foldl (fun s v => Interval.plus s
    (Interval.times (Interval.minus (G v) (LevelSet.step_pt ((G v).inf 0))) (d v)))
    (LevelSet.step_pt zero)
  let curve := LevelSet.step_quadI (fun v w =>
    Interval.minus (H v w) (LevelSet.step_pt ((H v w).inf 0))) d
  Interval.plus (Interval.plus (Interval.plus value slope)
    (Interval.times (LevelSet.step_pt (half one)) curve)) (LevelSet.step_remainder p f B d)

/-- The column `(exponent, generator)` of `αᵢ αⱼ` in row `var`. -/
@[step_of LevelSet.intersectSoundFloat]
def LevelSet.step_quadColumn (var i j : Fin n) (a : 𝕋) : (Fin n → ℕ) × Vec 𝕋 n :=
  (fun k => (if k = i then 1 else 0) + (if k = j then 1 else 0),
    fun l => if l = var then a else zero)

/-- The column of `αₒ`: the linear term in row `var`, the radius in row `o`. -/
@[step_of LevelSet.intersectSoundFloat]
def LevelSet.step_linColumn (var o : Fin n) (a r : 𝕋) : (Fin n → ℕ) × Vec 𝕋 n :=
  (fun k => if k = o then 1 else 0, fun l => if l = var then a else if l = o then r else zero)

/-- The exact coefficient of `αᵢ αⱼ`, `j ≥ i`: `-1/2 rᵢ rⱼ (Hᵢⱼ + Hⱼᵢ) / g`. -/
@[step_of LevelSet.intersectSoundFloat]
def LevelSet.step_quadCoeff (H : Fin n → Fin n → 𝕋) (r : Vec 𝕋 n) (g : 𝕋) (i j : Fin n) :
    Interval (Vec 𝕋 1) :=
  let h := if i = j then LevelSet.step_pt (H i i)
    else Interval.plus (LevelSet.step_pt (H i j)) (LevelSet.step_pt (H j i))
  (Interval.times (LevelSet.step_pt (neg (half one))) (Interval.times
    (Interval.times (LevelSet.step_pt (r i)) (LevelSet.step_pt (r j))) h)).rdivide
    (LevelSet.step_pt g)

/-- The exact coefficient of `αₒ`: `-gₒ rₒ / g`. -/
@[step_of LevelSet.intersectSoundFloat]
def LevelSet.step_linCoeff (go ro g : 𝕋) : Interval (Vec 𝕋 1) :=
  (Interval.times (LevelSet.step_pt (neg go)) (LevelSet.step_pt ro)).rdivide (LevelSet.step_pt g)

/-- The index pairs `i ≤ j`, by `i`. -/
@[step_of LevelSet.intersectSoundFloat]
def LevelSet.step_pairs (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter (i ≤ ·)).map fun j => (i, j)

/-- The polynomial zonotope that solves the expansion for the state `var`: `E` the interval of what
the stored coefficients leave of `f`. -/
@[step_of LevelSet.intersectSoundFloat]
def LevelSet.step_solved (m r : Vec 𝕋 n) (var : Fin n) (f₀ : 𝕋) (g : Vec 𝕋 n)
    (H : Fin n → Fin n → 𝕋) (E : Interval (Vec 𝕋 1)) : PolyZonotope (Vec 𝕋 n) :=
  let quad := (LevelSet.step_pairs n).map fun q =>
    (q, LevelSet.step_quadCoeff H r (g var) q.1 q.2)
  let lin := ((List.finRange n).filter (· ≠ var)).map fun o =>
    (o, LevelSet.step_linCoeff (g o) (r o) (g var))
  -- the center of the solved state and its radius
  let Q := Interval.minus (LevelSet.step_pt (m var))
    ((Interval.plus (LevelSet.step_pt f₀) E).rdivide (LevelSet.step_pt (g var)))
  let cv := (LevelSet.step_middle (Q.inf 0, Q.sup 0)).1
  let radius := maximum (subUp (Q.sup 0) cv) (subUp cv (Q.inf 0))
  -- every coefficient is the lower end of its interval, the widths go into the radius
  let width := fun (I : Interval (Vec 𝕋 1)) => subUp (I.sup 0) (I.inf 0)
  let slack := sumUp fun l : Fin (quad.map (width ·.2) ++ lin.map (width ·.2)).length =>
    (quad.map (width ·.2) ++ lin.map (width ·.2))[l]
  let columns := quad.map (fun q => LevelSet.step_quadColumn var q.1.1 q.1.2 (q.2.inf 0))
    ++ lin.map (fun o => LevelSet.step_linColumn var o.1 (o.2.inf 0) (r o.1))
  ⟨n, columns.length, 1, fun i => if i = var then cv else m i, fun l => columns[l].2,
    fun k l => columns[l].1 k, fun _ i => if i = var then addUp radius slack else zero,
    ⟨fun _ => zero, fun _ => zero⟩⟩

/-- The expansion on the contracted box: the box where it cannot or does not gain. -/
@[step_of LevelSet.intersectSoundFloat]
def LevelSet.step_expand (p : ℕ) (f : DynExpr 𝕋) (B : Interval (Vec 𝕋 n))
    (order : ℕ → Array (Array ℕ) → Array ℕ) :
    Interval (Vec 𝕋 n) ⊕ PolyZonotope (Vec 𝕋 n) :=
  let m := LevelSet.step_center B
  if LevelSet.step_regular p f B && LevelSet.step_regular p f (Interval.point m)
      && ltStrict zero (LevelSet.step_six (𝕋 := 𝕋)).1 then
    let r := LevelSet.step_reach B m
    let d := LevelSet.step_dev B m
    let g : Vec 𝕋 n := fun v => (LevelSet.step_value p m (f.diff n v)).inf 0
    let H := fun v w : Fin n => (LevelSet.step_value p m ((f.diff n v).diff n w)).inf 0
    if hv : LevelSet.step_argmax g < n then
      let var : Fin n := ⟨LevelSet.step_argmax g, hv⟩
      -- the error of the expansion, too large for the box to gain
      let total := Interval.plus (LevelSet.step_remainder p f B d) (Interval.times
        (LevelSet.step_pt (half one))
        (LevelSet.step_quadI (fun v w => LevelSet.step_pt (H v w)) d))
      let two : 𝕋 := addUp one one
      if (ltStrict zero (g var) || ltStrict (g var) zero)
          && !(ltStrict (mulUp two (r var))
            (mulUp two (LevelSet.step_middle (total.inf 0, total.sup 0)).2)) then
        .inr (((LevelSet.step_solved m r var (LevelSet.step_value p m f |>.inf 0) g H
          (LevelSet.step_left p f B m d)).construct order).nonzeroIndepGens)
      else .inl B
    else .inl B
  else .inl B

/-- The box of the set: its point rounded outward if it has no extent, else its interval. -/
@[step_of LevelSet.intersectSoundFloat]
def LevelSet.step_setBox (S : PolyZonotope (Vec 𝕋 n)) : Interval (Vec 𝕋 n) :=
  if S.q = 0 ∧ (List.finRange S.p).all (fun k => (List.finRange S.h).all fun l => S.E k l = 0)
  then ⟨fun i => addDown (addDown (S.c i) (sumDown fun l => S.G l i)) (S.I_error.inf i),
    fun i => addUp (addUp (S.c i) (sumUp fun l => S.G l i)) (S.I_error.sup i)⟩
  else S.interval

/-- A point box is dropped only where `f` is certified nonzero there and beyond the tolerance. -/
@[step_of LevelSet.intersectSoundFloat]
def LevelSet.step_pointExcluded (p : ℕ) (f : DynExpr 𝕋) (tol : 𝕋) (B : Interval (Vec 𝕋 n)) :
    Bool :=
  let R := LevelSet.step_rangeOf p B f
  f.isRegularCheck p B (Interval.point Fin.elim0 : Interval (Vec 𝕋 0))
    && (ltStrict zero (R.inf 0) || ltStrict (R.sup 0) zero)
    && !(le (absolute (R.inf 0)) tol && le (absolute (R.sup 0)) tol)


-- =====================================  MAIN DEFINITION  ====================================== --

def LevelSet.intersectSoundFloat (p k steps : ℕ) (f : DynExpr 𝕋) (tol : 𝕋)
    (order : ℕ → Array (Array ℕ) → Array ℕ) (S : PolyZonotope (Vec 𝕋 n)) :
    Option (Interval (Vec 𝕋 n) ⊕ PolyZonotope (Vec 𝕋 n)) :=
  let box := LevelSet.step_setBox S
  if (List.finRange n).all fun i => le (box.sup i) (box.inf i) then
    if LevelSet.step_pointExcluded p f tol box then none else some (.inl box)
  else (LevelSet.tightenDomainFloat p k steps [f] box).map fun B =>
    LevelSet.step_expand p f B order

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
