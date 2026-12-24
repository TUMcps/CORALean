module

public import CORALean.ContSet.Conversion.Float.Operations.Taylm_to_PolyZonotopeCora
public import CORALean.ContSet.Ellipsoid.Float.Ellipsoid
public import CORALean.ContSet.Ellipsoid.Float.Operations.GeneratorColumnsCora
public import CORALean.ContSet.Taylm.Float.Operations.ConstSparse
public import CORALean.ContSet.Taylm.Float.Operations.ElemLagrange
public import CORALean.ContSet.Taylm.Float.Operations.PlusMerged
public import CORALean.ContSet.Taylm.Float.Operations.Scale
public import CORALean.ContSet.Taylm.Float.Operations.TimesMerged
public import CORALean.Global.Float.PiBinary64
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `Ellipsoid.polyZonotopeCora`

CORA.cpp's `Ellipsoid::poly_zonotope` in its order, so that a run at the round-to-nearest scalar is
CORA.cpp's bit for bit on its lean backend. Taylor models of order `10` of the radius `r ∈ [0, 1]`
and the angles `v_i ∈ [0, 2π]` (`Taylm::from_interval`) give the unit ball in spherical coordinates:
every `b_j` starts as `r`; for `i = 1, …, n - 1`, `b_{i-1}` is multiplied by `cos v_i` and every
`b_j`, `j ≥ i`, by `sin v_i`. Coordinate `i` is the constant `q_i` plus `G_ij b_j` for `j = 0, …,
n - 1`, `G` the generator columns `Ellipsoid.generatorColumnsCora U s`; the models are the set of
`Taylm.polyZonotopeCora`. It is a nearest-only definition: no claim that the set encloses `E`.

## Inputs
* `E` – ellipsoid
* `U` – the left singular vectors of its shape matrix
* `s` – its singular values
* `order` – the order of the exponent columns, as `Taylm.polyZonotopeCora`

## Output
* the polynomial zonotope of `E`
-/

-- Authors:       Claude Opus 5.5
-- Written:       17-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The order of the models. -/
@[step_of Ellipsoid.polyZonotopeCora]
def Ellipsoid.step_orderCora : ℕ := 10

/-- The model of variable `i` over `[lo, hi]`: the center and the radius times the variable, the
zero terms left out. -/
@[step_of Ellipsoid.polyZonotopeCora]
def Ellipsoid.step_variableCora (i : Fin n) (lo hi : 𝕋) : Taylm 𝕋 n :=
  let mid := half (addUp lo hi)
  let rad := half (subUp hi lo)
  let isZero := fun a : 𝕋 => le a zero && le zero a
  ⟨(if isZero mid then [] else [(mid, fun _ => 0)]) ++
      (if isZero rad then [] else [(rad, Pi.single i 1)]),
    ⟨zero, zero⟩, ⟨zero, zero⟩, Ellipsoid.step_orderCora⟩

/-- An elementary function of a model; the model itself where it is out of the domain, which
`cos` and `sin` never are. -/
@[step_of Ellipsoid.polyZonotopeCora]
def Ellipsoid.step_elemCora (f : Taylm.TaylorFunction) (T : Taylm 𝕋 n) : Taylm 𝕋 n :=
  (Taylm.elemLagrange 20 20 f T).getD T

/-- The unit ball in spherical coordinates: angle `i` multiplies `b_{i-1}` by its cosine and
`b_i, …, b_{n-1}` by its sine. -/
@[step_of Ellipsoid.polyZonotopeCora]
def Ellipsoid.step_ballCora (v : Fin n → Taylm 𝕋 n) (r : Taylm 𝕋 n) : Array (Taylm 𝕋 n) :=
  (List.finRange n).foldl (fun b i =>
    if i.val = 0 then b else
      let c := Ellipsoid.step_elemCora .cos (v i)
      let s := Ellipsoid.step_elemCora .sin (v i)
      let b := b.modify (i.val - 1) fun t => Taylm.timesMerged Ellipsoid.step_orderCora t c
      (List.range (n - i.val)).foldl (fun b d =>
        b.modify (i.val + d) fun t => Taylm.timesMerged Ellipsoid.step_orderCora t s) b)
    (Array.replicate n r)


-- =====================================  MAIN DEFINITION  ====================================== --

def Ellipsoid.polyZonotopeCora (E : Ellipsoid 𝕋 n) (U : Mat 𝕋 n n) (s : Vec 𝕋 n)
    (order : ℕ → Array (Array ℕ) → Array ℕ) : PolyZonotope (Vec 𝕋 n) :=
  -- 1. the variables: the radius on `[0, 1]`, the angles on `[0, 2π]`
  let twoPi := addUp (piBinary64 (𝕋 := 𝕋)) piBinary64
  let v : Fin n → Taylm 𝕋 n := fun i =>
    Ellipsoid.step_variableCora i zero (if i.val = 0 then one else twoPi)
  -- 2. the unit ball in spherical coordinates
  let r := Taylm.constSparse n zero Ellipsoid.step_orderCora
  let b := Ellipsoid.step_ballCora v (if h : 0 < n then v ⟨0, h⟩ else r)
  -- 3. the ellipsoid `q + G b`, coordinate by coordinate
  let G := Ellipsoid.generatorColumnsCora U s
  let x : Fin n → Taylm 𝕋 n := fun i =>
    (List.finRange n).foldl (fun t j => t.plusMerged ((b.getD j.val r).scale (G i j)))
      (Taylm.constSparse n (E.q i) Ellipsoid.step_orderCora)
  -- 4. the polynomial zonotope of the models
  Taylm.polyZonotopeCora x order

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
