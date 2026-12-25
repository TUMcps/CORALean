module

public import CORALean.ContDynamics.LinParamSys.Definitions.InputSeries
public import CORALean.ContDynamics.LinParamSys.Operations.SeriesPowerFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.CorrCoeffLowTightFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.FactorialDownFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.FactorialUpFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.InvFactorialBoundsFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.PowUpFloat
public import CORALean.ContSet.Interval.Float.Operations.MatPlus
public import CORALean.ContSet.Interval.Float.Operations.Smul
public import CORALean.ContSet.Zonotope.Float.Operations.CompactZeros
public import CORALean.ContSet.Zonotope.Float.Operations.MatSmul
public import CORALean.ContSet.Zonotope.Float.Operations.ContainsBoxSolved
public import CORALean.ContSet.Zonotope.Float.Operations.MtimesMatZonotope
public import CORALean.ContSet.Zonotope.Float.Operations.OfEntryBounds
public import CORALean.ContSet.Zonotope.Float.Operations.ReduceGirard
public import CORALean.ContSet.Zonotope.Float.Instances
public import CORALean.ContSet.Conversion.Float.Operations.Zonotope_to_Interval
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `LinParamSys.inputSeriesFloat`, the input solution of one step of a parametric system

CORA's `priv_inputSolution` from the powers of the matrix times the step: the series of the inputs
`B U`, its remainder, the part of the constant input `B uTrans + c`, and the curvature of the
constant input from `priv_inputTie` with Liou's remainder. Every step rounds outward. The curvature
is dropped when `Zonotope.containsBoxSolved` certifies `-(B uTrans + c)` in `B U`, which tests the
constant input with its offset. At nearest it is CORA.cpp's arithmetic, in its order of generators.

## Inputs
* `B` – input matrix, if any
* `c` – constant offset
* `U` – centered input set
* `uTrans` – constant input
* `zonoPowers` – powers as matrix zonotopes
* `intPowers` – powers as interval matrices
* `rem` – remainder of the series
* `r` – step
* `normA` – norm bound of `A`
* `order` – zonotope order

## Output
* input solution, constant part and curvature, `none` where Liou's series has no bound
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       25-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m : ℕ}


namespace LinParamSys


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- A vector zonotope times a nonnegative `s`, the gaps paid into the box. -/
@[step_of LinParamSys.inputSeriesFloat]
def step_scaleZonoFloat (Z : Zonotope (Vec 𝕋 n)) (s : 𝕋) : Zonotope (Vec 𝕋 n) :=
  Zonotope.ofEntryBounds (fun i => mulDown (Z.c i) s) (fun i => mulUp (Z.c i) s)
    (fun i j => mulDown (Z.G j i) s) (fun i j => mulUp (Z.G j i) s)
    ⟨fun i => mulDown (Z.I_error.inf i) s, fun i => mulUp (Z.I_error.sup i) s⟩

/-- `M V` with the generators in CORA.cpp's order: `M c`, `C gⱼ`, `Gᵢ c`, `Gᵢ gⱼ`, `i` fastest. -/
@[step_of LinParamSys.inputSeriesFloat]
def step_matZonoTimesFloat (M : Zonotope (Mat 𝕋 n n)) (V : Zonotope (Vec 𝕋 n)) :
    Zonotope (Vec 𝕋 n) :=
  let P := Zonotope.mtimesMatZonotope M V                            -- `Gᵢ gⱼ` with `j` fastest
  let σ : Fin (M.h * V.h) ≃ Fin (M.h * V.h) := (finCongr (Nat.mul_comm _ _)).trans
    (finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans finProdFinEquiv))
  let e : Fin (V.h + M.h + M.h * V.h) ≃ Fin (V.h + M.h + M.h * V.h) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl _) σ).trans finSumFinEquiv)
  { h := V.h + M.h + M.h * V.h, c := P.c, G := fun k => P.G (e k), I_error := P.I_error }

/-- The zonotope of the box `[-b, b]`: one generator for each axis with a radius. -/
@[step_of LinParamSys.inputSeriesFloat]
def step_boxZonoFloat (b : Vec 𝕋 n) : Zonotope (Vec 𝕋 n) :=
  let axes := (List.finRange n).filter fun i => !le (b i) zero
  { h := axes.length
    c := fun _ => zero
    G := fun k i => if h : k < axes.length then (if i = axes[k] then b i else zero) else zero
    I_error := ⟨fun _ => zero, fun _ => zero⟩ }

end LinParamSys


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `priv_input_solution` rounded outward, from the powers of `r A` and the remainder. -/
def LinParamSys.inputSeriesFloat (B : Option (Mat 𝕋 n m)) (c : Vec 𝕋 n) (U : Zonotope (Vec 𝕋 m))
    (uTrans : Vec 𝕋 m) (zonoPowers : List (Zonotope (Mat 𝕋 n n)))
    (intPowers : List (Interval (Mat 𝕋 n n))) (rem : Interval (Mat 𝕋 n n)) (r normA : 𝕋)
    (order : ℕ) : Option (LinParamSys.InputSeries 𝕋 n) :=
  let η := zonoPowers.length + intPowers.length                             -- Taylor order
  -- 1. the inputs `V = B U` and the constant input `B uTrans + c`
  let V : Zonotope (Vec 𝕋 n) :=
    B.elim (Zonotope.origin n) fun B => Mtimes.mtimes (ContSet := 𝒵[𝕋]) B U
  let vLo : Vec 𝕋 n := B.elim c fun B i => addDown (dotDown (B i) uTrans) (c i)
  let vHi : Vec 𝕋 n := B.elim c fun B i => addUp (dotUp (B i) uTrans) (c i)
  let vTrans : Zonotope (Vec 𝕋 n) := Zonotope.ofEntryBounds (h := 0) vLo vHi
    (fun _ j => j.elim0) (fun _ j => j.elim0) ⟨fun _ => zero, fun _ => zero⟩
  -- 2. the terms of the series, `r/(i+1)!` times the `i`-th power, on `V` and alone
  let weight (i : ℕ) : 𝕋 × 𝕋 :=
    (divDown r (MatExp.factorialUp (i + 1)), divUp r (MatExp.factorialDown (i + 1)))
  let zonoTerms := zonoPowers.zipIdx.map fun e =>
    let w := weight (e.2 + 1)
    let T := Zonotope.matSmul w.1 w.2 e.1
    (LinParamSys.step_matZonoTimesFloat T V, T.matInterval.materialiseMat)
  let intTerms := intPowers.zipIdx.map fun e =>
    let w := weight (e.2 + zonoPowers.length + 1)
    let T := (Interval.smul w.1 w.2 e.1).materialiseMat
    (Mtimes.mtimes (𝕄 := ℐ[𝕋]) (ContSet := 𝒵[𝕋]) T V, T)
  let start : Interval (Mat 𝕋 n n) :=                                       -- `r I`
    ⟨fun i j => mulDown (if i = j then one else zero) r,
      fun i j => mulUp (if i = j then one else zero) r⟩
  let series := (zonoTerms ++ intTerms).foldl
    (fun st e => (Plus.plus st.1 e.1, (Interval.matPlus st.2 e.2).materialiseMat))
    (LinParamSys.step_scaleZonoFloat V r, start)
  -- 3. the remainder times the box of `V` joins the input set and the integral
  let box := V.interval
  let bound : Vec 𝕋 n := fun i => maximum (absolute (box.inf i)) (absolute (box.sup i))
  let remR := (Interval.smul r r rem).materialiseMat
  let inputSet := Plus.plus series.1 (Mtimes.mtimes (𝕄 := ℐ[𝕋]) (ContSet := 𝒵[𝕋]) remR
    (LinParamSys.step_boxZonoFloat bound))
  let integral := (Interval.matPlus series.2 remR).materialiseMat
  -- 4. the constant part and the input set without zero generators
  let trans := (Mtimes.mtimes (𝕄 := ℐ[𝕋]) (ContSet := 𝒵[𝕋]) integral vTrans).compactZeros
  let input := Zonotope.reduceGirard (Plus.plus inputSet.compactZeros trans) order
  -- 5. no curvature where `-(B uTrans + c)` is an input
  if Zonotope.containsBoxSolved V (-vHi) (-vLo) then
    some ⟨input, trans, Zonotope.origin n⟩
  else
    -- 6. the boxes `[κᵢ r, 0]` times the powers over `i!`, and Liou's remainder
    let term (i : ℕ) : Interval (Mat 𝕋 n n) :=
      let w := MatExp.invFactorialBounds i
      (Interval.smul w.inf w.sup (Interval.smul (mulDown (MatExp.corrCoeffLowTight i) r) zero
        (LinParamSys.seriesPower zonoPowers intPowers (i - 1)))).materialiseMat
    let tie := (List.range (η - 2)).foldl
      (fun sum k => (Interval.matPlus sum (term (k + 3))).materialiseMat) (term 2)
    let ε := divUp (mulUp normA r) (nsmulDown (η + 2) one)
    let d := mulDown (MatExp.factorialDown (η + 1)) (subDown one ε)
    if !(ltStrict zero (nsmulDown (η + 2) (one : 𝕋)) && ltStrict ε one && ltStrict zero d
      && (le normA zero || ltStrict zero normA)) then none else
    let phi := divUp (mulUp (MatExp.powUp (η + 1) normA) (MatExp.powUp (η + 1) r)) d
    let v := if le normA zero then zero else divUp phi normA
    let F := Interval.matPlus tie (⟨fun _ _ => neg v, fun _ _ => v⟩ : Interval (Mat 𝕋 n n))
    some ⟨input, trans, Mtimes.mtimes (𝕄 := ℐ[𝕋]) (ContSet := 𝒵[𝕋]) F.materialiseMat vTrans⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
