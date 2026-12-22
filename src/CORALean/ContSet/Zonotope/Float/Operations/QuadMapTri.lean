module

public import CORALean.ContSet.Zonotope.Float.Operations.AbsorbRoundingIfAny
public import CORALean.ContSet.Zonotope.Float.Operations.Basic
public import CORALean.ContSet.PolyZonotope.Float.Operations.QuadDown
public import CORALean.ContSet.PolyZonotope.Float.Operations.QuadUp
public import CORALean.ContSet.Interval.Float.Operations.Basic
public import CORALean.ContSet.Interval.Float.Operations.Materialise
public import CORALean.Global.StepOf
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-!
# `Zonotope.quadMapTri`, over a floating-point scalar

CORA's `@zonotope/quadMap` (`aux_quadMapSingle`) on the stored floats: with `Z = [c G]` and
`M = Zᵀ Q⁽ⁱ⁾ Z` of every output, the center is `M₀₀ + ½ Σₛ Mₛₛ` and the `N + N(N + 1)/2`
generators are the halved squares `½ Mₛₛ`, then the strict lower triangle of `M + Mᵀ` by columns,
against `Zonotope.quadMap`'s `(N + m + 1)²` through polynomial zonotopes. Center and generators are
rounded down and their gaps are the box, as in `cubMapDep`. An operand whose box is not zero has it
made into generators first. CORA's `nonzeroFilter` and the box for one nonzero output are exact
and left to the caller.

## Inputs
* `Q` – quadratic form per output coordinate
* `Z` – zonotope

## Output
* zonotope enclosing the quadratic image, with CORA's generators
-/

-- Authors:       Claude Sonnet 5.5, Claude Opus 5.5, Claude Opus 5.6
-- Written:       12-November-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n m : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The number of off-diagonal generators: column `j` of the strict lower triangle of an `(N + 1) ×
(N + 1)` matrix has `N - j` entries, `N(N + 1)/2` in all. -/
@[step_of Zonotope.quadMapTri]
abbrev Zonotope.step_quadMapTriPairs (N : ℕ) : ℕ := ∑ j : Fin N, (N - j.val)

/-- The column `j` of the `u`-th entry of the strict lower triangle, taken by columns. -/
@[step_of Zonotope.quadMapTri]
def Zonotope.step_quadMapTriCol (N : ℕ) (u : Fin (Zonotope.step_quadMapTriPairs N)) :
    Fin (N + 1) :=
  ⟨(finSigmaFinEquiv.symm u).1.val, by have := (finSigmaFinEquiv.symm u).1.2; omega⟩

/-- The row `r` of the `u`-th entry of the strict lower triangle, taken by columns. -/
@[step_of Zonotope.quadMapTri]
def Zonotope.step_quadMapTriRow (N : ℕ) (u : Fin (Zonotope.step_quadMapTriPairs N)) :
    Fin (N + 1) :=
  ⟨(finSigmaFinEquiv.symm u).1.val + 1 + (finSigmaFinEquiv.symm u).2.val, by
    have := (finSigmaFinEquiv.symm u).2.2; have := (finSigmaFinEquiv.symm u).1.2; omega⟩

/-- The entry `(a, b)` of `M = Zᵀ Q Z`, `z_aᵀ Q z_b`, rounded down: the row `Qᵀ z_a` bracketed, then
its dot product with `z_b`. -/
@[step_of Zonotope.quadMapTri]
def Zonotope.step_quadMapTriEntryDown (Q : Mat 𝕋 n n) {N : ℕ} (Zext : Fin (N + 1) → Vec 𝕋 n)
    (a b : Fin (N + 1)) : 𝕋 :=
  PolyZonotope.quadDown (Zext b) (mulVecDown (fun k j => Q j k) (Zext a))
    (mulVecUp (fun k j => Q j k) (Zext a))

/-- The entry `(a, b)` of `M = Zᵀ Q Z` rounded up. -/
@[step_of Zonotope.quadMapTri]
def Zonotope.step_quadMapTriEntryUp (Q : Mat 𝕋 n n) {N : ℕ} (Zext : Fin (N + 1) → Vec 𝕋 n)
    (a b : Fin (N + 1)) : 𝕋 :=
  PolyZonotope.quadUp (Zext b) (mulVecDown (fun k j => Q j k) (Zext a))
    (mulVecUp (fun k j => Q j k) (Zext a))

/-- The center `M₀₀ + ½ Σₛ Mₛₛ` of output `i`, rounded down. -/
@[step_of Zonotope.quadMapTri]
def Zonotope.step_quadMapTriCDown (Q : Fin m → Mat 𝕋 n n) (Z : Zonotope (Vec 𝕋 n)) : Vec 𝕋 m :=
  fun i =>
    let Zext : Fin (Z.h + 1) → Vec 𝕋 n := Fin.cons Z.c Z.G
    addDown (Zonotope.step_quadMapTriEntryDown (Q i) Zext 0 0)
      (sumDown fun s : Fin Z.h =>
        half (Zonotope.step_quadMapTriEntryDown (Q i) Zext s.succ s.succ))

/-- The center `M₀₀ + ½ Σₛ Mₛₛ` of output `i`, rounded up. -/
@[step_of Zonotope.quadMapTri]
def Zonotope.step_quadMapTriCUp (Q : Fin m → Mat 𝕋 n n) (Z : Zonotope (Vec 𝕋 n)) : Vec 𝕋 m :=
  fun i =>
    let Zext : Fin (Z.h + 1) → Vec 𝕋 n := Fin.cons Z.c Z.G
    addUp (Zonotope.step_quadMapTriEntryUp (Q i) Zext 0 0)
      (sumUp fun s : Fin Z.h =>
        half (Zonotope.step_quadMapTriEntryUp (Q i) Zext s.succ s.succ))

/-- The generators of output `i`, rounded down: the halved squares, then `M_rj + M_jr` down the
columns `j` of the strict lower triangle. -/
@[step_of Zonotope.quadMapTri]
def Zonotope.step_quadMapTriGDown (Q : Fin m → Mat 𝕋 n n) (Z : Zonotope (Vec 𝕋 n)) (i : Fin m) :
    Fin (Z.h + Zonotope.step_quadMapTriPairs Z.h) → 𝕋 :=
  let Zext : Fin (Z.h + 1) → Vec 𝕋 n := Fin.cons Z.c Z.G
  Fin.append (fun s : Fin Z.h => half (Zonotope.step_quadMapTriEntryDown (Q i) Zext s.succ s.succ))
    (fun u => addDown
      (Zonotope.step_quadMapTriEntryDown (Q i) Zext (Zonotope.step_quadMapTriRow Z.h u)
        (Zonotope.step_quadMapTriCol Z.h u))
      (Zonotope.step_quadMapTriEntryDown (Q i) Zext (Zonotope.step_quadMapTriCol Z.h u)
        (Zonotope.step_quadMapTriRow Z.h u)))

/-- The generators of output `i`, rounded up. -/
@[step_of Zonotope.quadMapTri]
def Zonotope.step_quadMapTriGUp (Q : Fin m → Mat 𝕋 n n) (Z : Zonotope (Vec 𝕋 n)) (i : Fin m) :
    Fin (Z.h + Zonotope.step_quadMapTriPairs Z.h) → 𝕋 :=
  let Zext : Fin (Z.h + 1) → Vec 𝕋 n := Fin.cons Z.c Z.G
  Fin.append (fun s : Fin Z.h => half (Zonotope.step_quadMapTriEntryUp (Q i) Zext s.succ s.succ))
    (fun u => addUp
      (Zonotope.step_quadMapTriEntryUp (Q i) Zext (Zonotope.step_quadMapTriRow Z.h u)
        (Zonotope.step_quadMapTriCol Z.h u))
      (Zonotope.step_quadMapTriEntryUp (Q i) Zext (Zonotope.step_quadMapTriCol Z.h u)
        (Zonotope.step_quadMapTriRow Z.h u)))

/-- The enclosure of the quadratic image of an operand whose box is zero: rounded-down center and
generators, and in the box what the rounding left. -/
@[step_of Zonotope.quadMapTri]
def Zonotope.step_quadMapTriCore (Q : Fin m → Mat 𝕋 n n) (Z : Zonotope (Vec 𝕋 n)) :
    Zonotope (Vec 𝕋 m) where
  h := Z.h + Zonotope.step_quadMapTriPairs Z.h
  c := Zonotope.step_quadMapTriCDown Q Z
  G := fun l i => Zonotope.step_quadMapTriGDown Q Z i l
  I_error := (Interval.residual (Zonotope.step_quadMapTriCDown Q Z)
      (Zonotope.step_quadMapTriCUp Q Z) (Zonotope.step_quadMapTriCDown Q Z)).plus
    (Zonotope.generatorError fun i l =>
      subUp (Zonotope.step_quadMapTriGUp Q Z i l) (Zonotope.step_quadMapTriGDown Q Z i l))


/-- Column and offset of entry `r` of a lower triangle whose columns from `j` on have `l`,
`l - 1`, … entries. -/
@[step_of Zonotope.quadMapTri]
def Zonotope.step_quadMapTriWalk : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, r, j => (j, r)
  | l + 1, r, j =>
    if r < l + 1 then (j, r) else Zonotope.step_quadMapTriWalk l (r - (l + 1)) (j + 1)

/-- Row and column of the `u`-th entry, found by a walk over the columns and checked, so that the
inverse of `finSigmaFinEquiv`, quadratic in `N` when run, is not evaluated. -/
@[step_of Zonotope.quadMapTri]
def Zonotope.step_quadMapTriPlace (N : ℕ) (u : Fin (Zonotope.step_quadMapTriPairs N)) :
    Fin (N + 1) × Fin (N + 1) :=
  let p := Zonotope.step_quadMapTriWalk N u.val 0
  if h : p.1 < N ∧ p.2 < N - p.1 ∧ (∑ i : Fin p.1, (N - i.val)) + p.2 = u.val then
    (⟨p.1 + 1 + p.2, by omega⟩, ⟨p.1, by omega⟩)
  else (Zonotope.step_quadMapTriRow N u, Zonotope.step_quadMapTriCol N u)

/-- `step_quadMapTriCore` with its tables stored once: the operand, the bracketed rows `Qᵀ z_a`, the
places of the lower triangle and both roundings of the center and the generators. -/
@[step_of Zonotope.quadMapTri]
def Zonotope.step_quadMapTriStored (Q : Fin m → Mat 𝕋 n n) (Z : Zonotope (Vec 𝕋 n)) :
    Zonotope (Vec 𝕋 m) :=
  let zs : Vector (Vector 𝕋 n) (Z.h + 1) := Vector.ofFn fun a =>
    Vector.ofFn ((Fin.cons Z.c Z.G : Fin (Z.h + 1) → Vec 𝕋 n) a)
  let z : Fin (Z.h + 1) → Vec 𝕋 n := fun a k => (zs[a.val]'a.isLt)[k.val]'k.isLt
  -- the rows `Qᵀ z_a`, rounded down and up, per output and column
  let wd : Vector (Vector (Vector 𝕋 n) (Z.h + 1)) m := Vector.ofFn fun i => Vector.ofFn fun a =>
    Vector.ofFn (mulVecDown (fun k j => Q i j k) (z a))
  let wu : Vector (Vector (Vector 𝕋 n) (Z.h + 1)) m := Vector.ofFn fun i => Vector.ofFn fun a =>
    Vector.ofFn (mulVecUp (fun k j => Q i j k) (z a))
  let rd := fun (i : Fin m) (a : Fin (Z.h + 1)) (k : Fin n) =>
    ((wd[i.val]'i.isLt)[a.val]'a.isLt)[k.val]'k.isLt
  let ru := fun (i : Fin m) (a : Fin (Z.h + 1)) (k : Fin n) =>
    ((wu[i.val]'i.isLt)[a.val]'a.isLt)[k.val]'k.isLt
  -- the entries of `Zᵀ Q Z`, and the places of the lower triangle by columns
  let dn := fun i a b => PolyZonotope.quadDown (z b) (rd i a) (ru i a)
  let up := fun i a b => PolyZonotope.quadUp (z b) (rd i a) (ru i a)
  let idx : Vector (Fin (Z.h + 1) × Fin (Z.h + 1)) (Zonotope.step_quadMapTriPairs Z.h) :=
    Vector.ofFn (Zonotope.step_quadMapTriPlace Z.h)
  let cd : Vector 𝕋 m := Vector.ofFn fun i =>
    addDown (dn i 0 0) (sumDown fun s : Fin Z.h => half (dn i s.succ s.succ))
  let cu : Vector 𝕋 m := Vector.ofFn fun i =>
    addUp (up i 0 0) (sumUp fun s : Fin Z.h => half (up i s.succ s.succ))
  -- the generators, the squares and then the lower triangle
  let gd : Vector (Vector 𝕋 m) (Z.h + Zonotope.step_quadMapTriPairs Z.h) := Vector.ofFn fun l =>
    Vector.ofFn fun i => Fin.append (fun s : Fin Z.h => half (dn i s.succ s.succ))
      (fun u => addDown (dn i (idx[u.val]'u.isLt).1 (idx[u.val]'u.isLt).2)
        (dn i (idx[u.val]'u.isLt).2 (idx[u.val]'u.isLt).1)) l
  let gu : Vector (Vector 𝕋 m) (Z.h + Zonotope.step_quadMapTriPairs Z.h) := Vector.ofFn fun l =>
    Vector.ofFn fun i => Fin.append (fun s : Fin Z.h => half (up i s.succ s.succ))
      (fun u => addUp (up i (idx[u.val]'u.isLt).1 (idx[u.val]'u.isLt).2)
        (up i (idx[u.val]'u.isLt).2 (idx[u.val]'u.isLt).1)) l
  { h := Z.h + Zonotope.step_quadMapTriPairs Z.h
    c := fun i => cd[i.val]'i.isLt
    G := fun l i => (gd[l.val]'l.isLt)[i.val]'i.isLt
    I_error := ((Interval.residual (fun i => cd[i.val]'i.isLt) (fun i => cu[i.val]'i.isLt)
        (fun i => cd[i.val]'i.isLt)).plus (Zonotope.generatorError fun i l =>
          subUp ((gu[l.val]'l.isLt)[i.val]'i.isLt)
            ((gd[l.val]'l.isLt)[i.val]'i.isLt))).materialise }


-- =====================================  MAIN DEFINITION  ====================================== --

/-- CORA's `quadMap` of a zonotope: `N + N(N + 1)/2` generators, the squares then the lower
triangle of `M + Mᵀ` by columns. -/
def Zonotope.quadMapTri (Q : Fin m → Mat 𝕋 n n) (Z : Zonotope (Vec 𝕋 n)) :
    Zonotope (Vec 𝕋 m) :=
  Zonotope.step_quadMapTriStored Q Z.absorbRoundingIfAny

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
