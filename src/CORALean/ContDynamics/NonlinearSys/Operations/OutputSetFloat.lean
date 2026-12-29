module

public import CORALean.ContDynamics.NonlinearSys.Operations.DynModelFloat
public import CORALean.Global.Float.BilinUp
public import CORALean.ContSet.Zonotope.Float.Instances
public import CORALean.ContSet.Zonotope.Float.Operations.Point
public import CORALean.ContSet.Zonotope.Float.Operations.CompactZeros
public import CORALean.ContSet.Conversion.Float.Operations.Interval_to_Zonotope
public import CORALean.ContSet.Conversion.Float.Operations.Zonotope_to_Interval

@[expose] public section

/-!
# `NonlinearSys.outputSetFloat`, the values of an output equation over sets

CORA's `contDynamics/outputSet` [1] at order 2, in `𝕋`: the output equation `g(x, u)`, given as
trees, is expanded at the centers `(xs, us)` of the sets, `g(xs, us) + J_x (R - xs) +
J_u (U - us)`, and the Lagrange remainder `[-l, l]`, `lᵢ = ½ dzᵀ |Hᵢ| dz`, is added, the Hessians
taken over the boxes of the sets and `dz` the largest distances from the centers. Every operation is
outward-rounded; the zero generators are dropped. A differential-algebraic system passes its
algebraic variables with the states.

## Inputs
* `p` – the tuning of the elementary functions
* `g` – the tree of each output, the inputs after the states
* `R` – the set of the states
* `U` – the set of the inputs

## Output
* the set of the outputs; `none` without a state, where a center lies outside its set's box, or
  where a tree or one of its derivatives is not certified smooth on the boxes

## References

* [1] `contDynamics/@contDynamics/outputSet.m`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps Plus

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m r : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The model of output `i`: a field whose every component is `g i`, so that row `0` of its
value, Jacobians and Hessians are those of the output. -/
@[step_of NonlinearSys.outputSetFloat]
def NonlinearSys.step_outputModelFloat (p : ℕ) (g : Fin r → DynExpr 𝕋) (i : Fin r) :
    NonlinearSys.FloatHessModel 𝕋 n m :=
  NonlinearSys.dynModelFloat p n m fun _ => g i

/-- Whether `c` lies in the box `I`, checked on the floats. -/
@[step_of NonlinearSys.outputSetFloat]
def NonlinearSys.step_insideFloat {k : ℕ} (I : Interval (Vec 𝕋 k)) (c : Vec 𝕋 k) : Bool :=
  (List.finRange k).all fun i => le (I.inf i) (c i) && le (c i) (I.sup i)


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `g(xs, us) + J_x (R - xs) + J_u (U - us) + [-l, l]` at the centers of `R` and `U`. -/
def NonlinearSys.outputSetFloat (p : ℕ) (g : Fin r → DynExpr 𝕋) (R : Zonotope (Vec 𝕋 n))
    (U : Zonotope (Vec 𝕋 m)) : Option (Zonotope (Vec 𝕋 r)) :=
  if hn : 0 < n then
    let xs := R.c; let us := U.c                              -- the centers
    let X := R.interval.materialise; let Ub := U.interval.materialise  -- the boxes
    let fm := fun i => NonlinearSys.step_outputModelFloat (n := n) (m := m) p g i
    let Px := Interval.point xs; let Pu := Interval.point us
    if !(NonlinearSys.step_insideFloat X xs && NonlinearSys.step_insideFloat Ub us
        && (List.finRange r).all fun i => (fm i).dom X Ub && (fm i).dom Px Pu) then none else
    let row : Fin n := ⟨0, hn⟩
    let v : Interval (Vec 𝕋 r) :=                                       -- g(xs, us)
      ⟨fun i => ((fm i).f Px Pu).inf row, fun i => ((fm i).f Px Pu).sup row⟩
    let Jx : Interval (Mat 𝕋 r n) :=                                    -- ∂g/∂x at the centers
      ⟨fun i => ((fm i).jacX Px Pu).inf row, fun i => ((fm i).jacX Px Pu).sup row⟩
    let Ju : Interval (Mat 𝕋 r m) :=                                    -- ∂g/∂u at the centers
      ⟨fun i => ((fm i).jacU Px Pu).inf row, fun i => ((fm i).jacU Px Pu).sup row⟩
    let IHx := Interval.plus X (Interval.point (-xs))                   -- X - xs
    let IHu := Interval.plus Ub (Interval.point (-us))                  -- U - us
    let dz : Vec 𝕋 (n + m) := Fin.append IHx.normMag IHu.normMag         -- dz = [dx; du]
    let l : Vec 𝕋 r := fun i =>                                         -- ½ dzᵀ |Hᵢ| dz
      let H := (fm i).hess X Ub row
      half (bilinUp dz (fun a b => maximum (absolute (H.inf a b)) (absolute (H.sup a b))) dz)
    let lin := Plus.plus (S := Zonotope (Vec 𝕋 r))                -- the linear part
      (Plus.plus (S := Zonotope (Vec 𝕋 r)) v.zonotope
        (Mtimes.mtimes (𝕄 := ℐ[𝕋]) (ContSet := 𝒵[𝕋]) Jx (R ⊞ Zonotope.point (-xs))))
      (Mtimes.mtimes (𝕄 := ℐ[𝕋]) (ContSet := 𝒵[𝕋]) Ju (U ⊞ Zonotope.point (-us)))
    some (Plus.plus (S := Zonotope (Vec 𝕋 r)) lin                -- with the remainder
      (Interval.zonotope ⟨-l, l⟩)).compactZeros
  else none

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
