module

public import CORALean.ContSet.Interval.Float.Operations.Basic
public import CORALean.ContSet.Interval.Float.Operations.Materialise
public import CORALean.ContSet.PolyZonotope.Float.Operations.QuadDown
public import CORALean.ContSet.PolyZonotope.Float.Operations.QuadUp
public import CORALean.ContSet.Zonotope.Float.Operations.AbsorbRoundingIfAny
public import CORALean.ContSet.Zonotope.Float.Operations.Basic
public import CORALean.ContSet.Zonotope.Real.Operations.CubIdx
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `Zonotope.cubMap`, over a floating-point scalar

CORA's `@zonotope/cubMap`: an enclosure of `{ (xᵀ T x) * x | x ∈ Z }`, `zᵢ = Σₖ xₖ (xᵀ T{i,k} x)`,
by a zonotope. With `N = h + 1` columns `[c, G]` the generators are the `N(N + 1)(N + 2)/6 - 1`
monomials `β_x β_y β_w`, `x ≤ y ≤ w`, of CORA's `aux_cubMapSingle`, equal ones added up, in its
order and with its order of operations. The squares `β_y²` are halved and half of them join the
center. Center and generators are rounded down and what that leaves is the box; a box of the
operand is made into generators first. The products of factors are enclosed, not tracked, so this
is an outer enclosure (`cubMap_outer`). `ConZonotope.cubMap` keeps all `N³` columns (`cubMapDep`).

## Inputs
* `T` – cubic tensor
* `Z` – zonotope

## Output
* zonotope enclosing the cubic image
-/

-- Authors:       Claude Opus 5.5, Claude Opus 5.6
-- Written:       12-October-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n m N : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- `Q + Qᵀ` on the upper triangle of `Q = Zᵀ T{i,k} Z` for every `k`, both roundings: the rows
`z_aᵀ T{i,k}` first, then their products with `z_b`. -/
@[step_of Zonotope.cubMap]
def Zonotope.step_cubMapFolded (T : Fin n → Mat 𝕋 n n) (z : Fin N → Vec 𝕋 n) :
    Vector (Vector (Vector (𝕋 × 𝕋) N) N) n :=
  Vector.ofFn fun k =>
    let rows : Vector (Vector (𝕋 × 𝕋) n) N := Vector.ofFn fun a => Vector.ofFn fun r =>
      (mulVecDown (fun r j => T k j r) (z a) r, mulVecUp (fun r j => T k j r) (z a) r)
    let entry : Fin N → Fin N → 𝕋 × 𝕋 := fun a b =>
      (PolyZonotope.quadDown (z b) (fun r => rows[a][r].1) (fun r => rows[a][r].2),
        PolyZonotope.quadUp (z b) (fun r => rows[a][r].1) (fun r => rows[a][r].2))
    -- the upper entry first
    Vector.ofFn fun a => Vector.ofFn fun b =>
      if a < b then (addDown (entry a b).1 (entry b a).1, addUp (entry a b).2 (entry b a).2)
      else if a = b then entry a a else (zero, zero)

/-- CORA's `listQuad{j}(a, b) = Σₖ Z(k, j) · folded_k(a, b)`, both roundings, summed from `k = 0`
on. -/
@[step_of Zonotope.cubMap]
def Zonotope.step_cubMapListQuad (T : Fin n → Mat 𝕋 n n) (z : Fin N → Vec 𝕋 n) :
    Vector (Vector (Vector (𝕋 × 𝕋) N) N) N :=
  let folded := Zonotope.step_cubMapFolded T z
  Vector.ofFn fun j => Vector.ofFn fun a => Vector.ofFn fun b =>
    -- `sumDown` starts at its last entry, so the entries are reversed
    (PolyZonotope.quadDown (fun k => z j k.rev) (fun k => folded[k.rev][a][b].1)
        (fun k => folded[k.rev][a][b].2),
      PolyZonotope.quadUp (fun k => z j k.rev) (fun k => folded[k.rev][a][b].1)
        (fun k => folded[k.rev][a][b].2))

/-- The coefficient of the monomial `x ≤ y ≤ w`: its three orders added up. -/
@[step_of Zonotope.cubMap]
def Zonotope.step_cubMapMonomial (W : Vector (Vector (Vector (𝕋 × 𝕋) N) N) N)
    (x y w : Fin N) : 𝕋 × 𝕋 :=
  let second := if x < y ∧ y < w then W[y][x][w] else (zero, zero)
  let third := if x < w then W[w][x][y] else (zero, zero)
  (addDown (addDown W[x][y][w].1 second.1) third.1, addUp (addUp W[x][y][w].2 second.2) third.2)

/-- The monomials `x ≤ y ≤ w` without the constant one, in lexicographic order. -/
@[step_of Zonotope.cubMap]
def Zonotope.step_cubMapKept (N : ℕ) : Array (Fin ((N + 1) * (N + 1) * (N + 1))) :=
  List.toArray <| (List.finRange _).filter fun l =>
    let t := Real.Zonotope.cubIdx (N + 1) (N + 1) (N + 1) l
    t.1.1 ≤ t.1.2 ∧ t.1.2 ≤ t.2 ∧ ¬(t.1.1 = 0 ∧ t.1.2 = 0 ∧ t.2 = 0)

/-- The generator of the monomial `l` from its coefficient: half of it for a square `β_y²`. -/
@[step_of Zonotope.cubMap]
def Zonotope.step_cubMapGen (W : Vector (Vector (Vector (𝕋 × 𝕋) (N + 1)) (N + 1)) (N + 1))
    (l : Fin ((N + 1) * (N + 1) * (N + 1))) : 𝕋 × 𝕋 :=
  let t := Real.Zonotope.cubIdx (N + 1) (N + 1) (N + 1) l
  let v := Zonotope.step_cubMapMonomial W t.1.1 t.1.2 t.2
  if t.1.1 = 0 ∧ t.1.2 = t.2 then (half v.1, half v.2) else v

/-- The center: the constant monomial and the sum of the halved squares. -/
@[step_of Zonotope.cubMap]
def Zonotope.step_cubMapCenter
    (W : Vector (Vector (Vector (𝕋 × 𝕋) (N + 1)) (N + 1)) (N + 1)) : 𝕋 × 𝕋 :=
  let square := fun y : Fin N => Zonotope.step_cubMapMonomial W 0 y.succ y.succ
  (addDown (Zonotope.step_cubMapMonomial W 0 0 0).1 (sumDown fun y => half (square y).1),
    addUp (Zonotope.step_cubMapMonomial W 0 0 0).2 (sumUp fun y => half (square y).2))

/-- The enclosure of the cubic image of an operand whose box is zero: rounded-down center and
generators, and in the box what the rounding left. -/
@[step_of Zonotope.cubMap]
def Zonotope.step_cubMapCore (T : Fin m → Fin n → Mat 𝕋 n n) (Z : Zonotope (Vec 𝕋 n)) :
    Zonotope (Vec 𝕋 m) :=
  let zs : Vector (Vector 𝕋 n) (Z.h + 1) := Vector.ofFn fun a =>
    Vector.ofFn ((Fin.cons Z.c Z.G : Fin (Z.h + 1) → Vec 𝕋 n) a)
  let W : Vector (Vector (Vector (Vector (𝕋 × 𝕋) (Z.h + 1)) (Z.h + 1)) (Z.h + 1)) m :=
    Vector.ofFn fun i => Zonotope.step_cubMapListQuad (T i) fun a k => zs[a][k]
  let kept := Zonotope.step_cubMapKept Z.h
  -- center and generators, both roundings, stored
  let c : Vector (𝕋 × 𝕋) m := Vector.ofFn fun i => Zonotope.step_cubMapCenter W[i]
  let G : Vector (Vector (𝕋 × 𝕋) m) kept.size :=
    Vector.ofFn fun (l : Fin kept.size) => Vector.ofFn fun i => Zonotope.step_cubMapGen W[i] kept[l]
  { h := kept.size
    c := fun i => c[i].1
    G := fun l i => G[l][i].1
    I_error := ((Interval.residual (fun i => c[i].1) (fun i => c[i].2) (fun i => c[i].1)).plus
      (Zonotope.generatorError fun i (l : Fin kept.size) =>
        subUp G[l][i].2 G[l][i].1)).materialise }


-- =====================================  MAIN DEFINITION  ====================================== --

/-- CORA's `cubMap` of one zonotope, with one generator per monomial. -/
def Zonotope.cubMap (T : Fin m → Fin n → Mat 𝕋 n n) (Z : Zonotope (Vec 𝕋 n)) :
    Zonotope (Vec 𝕋 m) :=
  Zonotope.step_cubMapCore T Z.absorbRoundingIfAny

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
