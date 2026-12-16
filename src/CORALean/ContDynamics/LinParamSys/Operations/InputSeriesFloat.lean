module

public import CORALean.ContSet.Zonotope.Float.Instances
public import CORALean.ContSet.Zonotope.Float.Operations.CompactZeros
public import CORALean.ContSet.Zonotope.Float.Operations.ReduceGirard
public import CORALean.ContSet.Conversion.Float.Operations.Zonotope_to_Interval

@[expose] public section

/-!
# CORA.cpp's input solution of a linear parametric system, in floats

CORA.cpp's `priv_input_solution` (CORA's `priv_inputSolution.m`, `priv_inputTie.m`) in its
operation order, so that a run at the round-to-nearest scalar is CORA.cpp's bit for bit: `V = B U`
and `B u + c`, the series over the step (`V r`, the matrix-zonotope powers, the interval powers
mapped over `V`, the integral beside it), the remainder over the box of `V`, the constant part
without zero generators, the input set reduced to the order, and the curvature of the constant
input from the boxes `[lower, 0]` of the powers plus Liou's remainder. The series, the weights
`1/k!` and `r/(k+1)!`, the lower ends of the boxes (libm's `pow`), Liou's `phi`, `‖A‖` and
whether the inputs hold the origin are inputs.

## Inputs
* `B` – input matrix, none for no input matrix
* `c` – offset
* `U` – centered input set
* `uTrans` – constant input
* `zonoPowers` – the matrix-zonotope powers of the series
* `intPowers` – the interval powers of the series
* `rem` – the remainder of the series
* `r` – the step
* `fact` – the factorials, `fact[j] = (j+1)!`
* `lowers` – the lower ends of the boxes, orders `2` to the Taylor order
* `phi` – Liou's bound
* `normA` – the infinity norm of `A`
* `holds` – whether `B U + c` holds the origin
* `order` – the order of the input set

## Output
* the input solution, its constant part and the curvature of the constant input
-/

-- Authors:       Claude Sonnet 5.5
-- Written:       17-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

namespace LinParamSys

/-- A vector zonotope scaled by `s`: the center and the generators. -/
@[step_of LinParamSys.inputSeriesFloat]
def step_scaleZonoFloat (Z : Zonotope (Vec 𝕋 n)) (s : 𝕋) : Zonotope (Vec 𝕋 n) where
  h := Z.h
  c := fun i => mulUp (Z.c i) s
  G := fun j i => mulUp (Z.G j i) s
  I_error := Z.I_error

/-- A matrix zonotope scaled by `s`. -/
@[step_of LinParamSys.inputSeriesFloat]
def step_scaleMatZonoFloat (Z : Zonotope (Mat 𝕋 n n)) (s : 𝕋) : Zonotope (Mat 𝕋 n n) where
  h := Z.h
  c := fun i j => mulUp (Z.c i j) s
  G := fun k i j => mulUp (Z.G k i j) s
  I_error := Z.I_error

/-- An interval matrix scaled by the non-negative `s`. -/
@[step_of LinParamSys.inputSeriesFloat]
def step_scaleIntervalFloat (I : Interval (Mat 𝕋 n n)) (s : 𝕋) : Interval (Mat 𝕋 n n) :=
  ⟨fun i j => mulDown (I.inf i j) s, fun i j => mulUp (I.sup i j) s⟩

/-- The sum of two interval matrices. -/
@[step_of LinParamSys.inputSeriesFloat]
def step_plusIntervalFloat (I J : Interval (Mat 𝕋 n n)) : Interval (Mat 𝕋 n n) :=
  ⟨fun i j => addDown (I.inf i j) (J.inf i j), fun i j => addUp (I.sup i j) (J.sup i j)⟩

/-- The product of an interval matrix and the box `[lower, 0]`: the least and the largest of the
four products of each entry. -/
@[step_of LinParamSys.inputSeriesFloat]
def step_timesBoxFloat (M : Interval (Mat 𝕋 n n)) (lower : 𝕋) : Interval (Mat 𝕋 n n) :=
  let lo (i j : Fin n) : 𝕋 :=
    minimum (minimum (mulDown (M.inf i j) lower) (mulDown (M.inf i j) zero))
      (minimum (mulDown (M.sup i j) lower) (mulDown (M.sup i j) zero))
  let hi (i j : Fin n) : 𝕋 :=
    maximum (maximum (mulUp (M.inf i j) lower) (mulUp (M.inf i j) zero))
      (maximum (mulUp (M.sup i j) lower) (mulUp (M.sup i j) zero))
  ⟨lo, hi⟩

/-- The product of a matrix zonotope and a vector zonotope in CORA.cpp's order: the center, then
`C gⱼ` for each generator of the vector, then `Gᵢ c`, then `Gᵢ gⱼ` with `i` fastest. -/
@[step_of LinParamSys.inputSeriesFloat]
def step_matZonoTimesFloat (M : Zonotope (Mat 𝕋 n n)) (V : Zonotope (Vec 𝕋 n)) :
    Zonotope (Vec 𝕋 n) :=
  let prod (A : Mat 𝕋 n n) (v : Vec 𝕋 n) : Vec 𝕋 n := fun i =>
    (List.finRange n).foldr (fun q acc => addUp (mulUp (A i q) (v q)) acc) zero
  let gens : List (Vec 𝕋 n) :=
    (List.finRange V.h).map (fun j => prod M.c (V.G j)) ++
    (List.finRange M.h).map (fun i => prod (M.G i) V.c) ++
    (List.finRange V.h).flatMap (fun j => (List.finRange M.h).map (fun i => prod (M.G i) (V.G j)))
  { h := gens.length
    c := prod M.c V.c
    G := fun k => gens.getD k (fun _ => zero)
    I_error := V.I_error }

/-- The zonotope of the box `[-b, b]` of the radius `b`: one generator for each axis with a
radius. -/
@[step_of LinParamSys.inputSeriesFloat]
def step_boxZonoFloat (b : Vec 𝕋 n) : Zonotope (Vec 𝕋 n) :=
  let axes := (List.finRange n).filter fun i => !le (b i) zero
  { h := axes.length
    c := fun _ => zero
    G := fun k i => if h : k < axes.length then (if i = axes[k] then b i else zero) else zero
    I_error := ⟨fun _ => zero, fun _ => zero⟩ }

/-- The point `v` as a zonotope. -/
@[step_of LinParamSys.inputSeriesFloat]
def step_pointFloat (v : Vec 𝕋 n) : Zonotope (Vec 𝕋 n) := Zonotope.point v

end LinParamSys


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The input solution, its constant part and the curvature of the constant input. -/
def LinParamSys.inputSeriesFloat (B : Option (Mat 𝕋 n m)) (c : Vec 𝕋 n) (U : Zonotope (Vec 𝕋 m))
    (uTrans : Vec 𝕋 m) (zonoPowers : List (Zonotope (Mat 𝕋 n n)))
    (intPowers : List (Interval (Mat 𝕋 n n))) (rem : Interval (Mat 𝕋 n n)) (r : 𝕋)
    (fact lowers : List 𝕋) (phi normA : 𝕋) (holds : Bool) (order : ℕ) :
    Zonotope (Vec 𝕋 n) × Zonotope (Vec 𝕋 n) × Zonotope (Vec 𝕋 n) :=
  -- the inputs V = B U and B u + c
  let V : Zonotope (Vec 𝕋 n) := match B with
    | some B => Mtimes.mtimes (ContSet := 𝒵[𝕋]) B U
    | none => Zonotope.origin n
  let vTrans : Vec 𝕋 n := fun i => addUp (match B with
    | some B => (List.finRange m).foldr (fun q acc => addUp (mulUp (B i q) (uTrans q)) acc) zero
    | none => zero) (c i)
  let weight (i : ℕ) : 𝕋 := divUp r (fact.getD i one)
  -- the series: V r, the matrix-zonotope powers, then the interval powers, mapped over V
  let start : Interval (Mat 𝕋 n n) :=
    ⟨fun i j => mulUp (if i = j then one else zero) r,
      fun i j => mulUp (if i = j then one else zero) r⟩
  let afterZono := (zonoPowers.zipIdx).foldl
    (fun (st : Zonotope (Vec 𝕋 n) × Interval (Mat 𝕋 n n)) (e : Zonotope (Mat 𝕋 n n) × ℕ) =>
      let term := LinParamSys.step_scaleMatZonoFloat e.1 (weight (e.2 + 1))
      (Plus.plus st.1 (LinParamSys.step_matZonoTimesFloat term V),
        LinParamSys.step_plusIntervalFloat st.2 term.matInterval))
    (LinParamSys.step_scaleZonoFloat V r, start)
  let afterInt := (intPowers.zipIdx).foldl
    (fun (st : Zonotope (Vec 𝕋 n) × Interval (Mat 𝕋 n n)) (e : Interval (Mat 𝕋 n n) × ℕ) =>
      let term := LinParamSys.step_scaleIntervalFloat e.1 (weight (e.2 + zonoPowers.length + 1))
      (Plus.plus st.1 (Mtimes.mtimes (𝕄 := ℐ[𝕋]) (ContSet := 𝒵[𝕋]) term V),
        LinParamSys.step_plusIntervalFloat st.2 term))
    afterZono
  -- the remainder times the box of V joins the input set and the integral
  let box := V.interval
  let bound : Vec 𝕋 n := fun i => maximum (absolute (box.inf i)) (absolute (box.sup i))
  let remR := LinParamSys.step_scaleIntervalFloat rem r
  let inputSet := Plus.plus afterInt.1 (Mtimes.mtimes (𝕄 := ℐ[𝕋]) (ContSet := 𝒵[𝕋]) remR
    (LinParamSys.step_boxZonoFloat bound))
  let integral := LinParamSys.step_plusIntervalFloat afterInt.2 remR
  -- the constant part of the input solution and the input set without zero generators
  let point := LinParamSys.step_pointFloat vTrans
  let trans := (Mtimes.mtimes (𝕄 := ℐ[𝕋]) (ContSet := 𝒵[𝕋]) integral point).compactZeros
  -- the curvature: none if the inputs hold the origin, else the boxes of the powers and the tie
  let power (i : ℕ) : Interval (Mat 𝕋 n n) :=
    if i ≤ zonoPowers.length then
      (zonoPowers.getD (i - 1) (Zonotope.pointMat fun _ _ => zero)).matInterval
    else intPowers.getD (i - zonoPowers.length - 1) ⟨fun _ _ => zero, fun _ _ => zero⟩
  let term (i : ℕ) : Interval (Mat 𝕋 n n) :=
    LinParamSys.step_scaleIntervalFloat (LinParamSys.step_timesBoxFloat (power (i - 1))
      (lowers.getD (i - 2) zero)) (divUp one (fact.getD (i - 1) one))
  let tie := (List.range (lowers.length - 1)).foldl
    (fun sum k => LinParamSys.step_plusIntervalFloat sum (term (k + 3))) (term 2)
  let v := divUp phi normA
  let curvature := if holds then Zonotope.origin n else Mtimes.mtimes (𝕄 := ℐ[𝕋]) (ContSet := 𝒵[𝕋])
    (LinParamSys.step_plusIntervalFloat tie ⟨fun _ _ => neg v, fun _ _ => v⟩) point
  -- the input solution, its constant part and the curvature
  (Zonotope.reduceGirard (Plus.plus inputSet.compactZeros trans) order, trans, curvature)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
