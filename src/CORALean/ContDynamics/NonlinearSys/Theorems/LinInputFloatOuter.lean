module

public import CORALean.ContDynamics.NonlinearSys.Operations.LinInputFloat
public import CORALean.ContDynamics.NonlinearSys.Theorems.SlopeRemainderAbstractionError
public import CORALean.ContSet.Zonotope.Float.Theorems.RecenterSubMem
public import CORALean.ContSet.Conversion.Float.Theorems.IntervalZonotopeContains
public import CORALean.ContSet.Conversion.Real.Theorems.IntervalZonotopeContains

@[expose] public section

/-!
# `linInputFloat` holds every input the linearized system needs

The deviation-coordinate counterpart of `linInput_outer`: for a state `x` in the
certified box and an input `u ∈ U`, `f(x,u) - A(x - x✱)` is in `linInputFloat`,
so `δ = x - x✱` solves `δ̇ = A δ + ũ` with `ũ` there. Split as `f(x✱,u✱)`, then
`B(u - u✱)`, then the remainder `slopeRemainder_abstractionError` places, each in
its own summand.

## Inputs
* `fm` – float model
* `sys` – system
* `A` – state Jacobian center
* `B` – input Jacobian center
* `xs` – state expansion point
* `X` – state box
* `U` – input zonotope
* `U'` – input box
* `x` – state
* `u` – admissible input

## Hypotheses
* `h` – model encloses system
* `hD` – the model holds on the boxes
* `hDs` – the model holds at the expansion point
* `hxs` – expansion point in box
* `hU` – input zonotope in box
* `hus` – input center in box
* `hx` – state in box
* `hu` – input in zonotope

## Conclusion
* the field less its linear part lies in the input set
-/

-- Authors:       Claude Opus 5.5
-- Written:       01-October-2026
-- Last update:   21-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic Matrix ContSet ContSetLike

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

/-- Where `fm` encloses `sys`, `X` holds `x` and `x✱`, and `U'` holds `U` and its
center, `f(x, u) - A(x - x✱)` lies in `linInputFloat`. -/
theorem NonlinearSys.FloatModel.Encloses.linInputFloat_outer
    {fm : NonlinearSys.FloatModel 𝕋 n m} {sys : NonlinearSys n m} (h : fm.Encloses sys)
    (A : Mat 𝕋 n n) (B : Mat 𝕋 n m) {xs : Vec 𝕋 n} {X : Interval (Vec 𝕋 n)}
    {U : Zonotope (Vec 𝕋 m)} {U' : Interval (Vec 𝕋 m)} (hD : fm.dom X U' = true)
    (hDs : fm.dom (Interval.point xs) (Interval.point U.c) = true) (hxs : toRealVec xs ∈ X.toSet)
    (hU : U.toSet ⊆ U'.toSet) (hus : toRealVec U.c ∈ U'.toSet)
    {x : Vec ℝ n} {u : Vec ℝ m} (hx : x ∈ X.toSet) (hu : u ∈ U.toSet) : -- --- CONCL ---
    sys.f x u - Scalar.toRealMat A *ᵥ (x - toRealVec xs)
      ∈ (fm.linInputFloat A B xs X U U').toSet := by -- --- PROOF ---
  set us := toRealVec U.c with hus_def
  have hL := (h.slopeRemainder_abstractionError A B hD hxs hus).encloses x hx u (hU hu)
  -- `f(x✱, u✱)`, from the model at the point
  have hf₀ : sys.f (toRealVec xs) us ∈ (fm.f (Interval.point xs) (Interval.point U.c)).toSet :=
    h.f_mem _ _ hDs _ (Interval.mem_point (α := Vec 𝕋 n) xs) _
      (Interval.mem_point (α := Vec 𝕋 m) U.c)
  -- `B(u - u✱)`, `u - u✱` being in `U`'s recentered set
  have hBu : Scalar.toRealMat B *ᵥ (u - us) ∈ toSet
    (Mtimes.mtimes (𝕄 := Mat 𝕋) (ContSet := 𝒵[𝕋]) B
      (Recenter.recenter U)) :=
    Mtimes.mtimes_outer (𝕄 := Mat 𝕋) (ContSet := 𝒵[𝕋]) B _
      (Set.mem_biUnion (Set.mem_singleton _)
      (Set.mem_image_of_mem _ (Zonotope.sub_center_mem_recenter hu)))
  have hsplit : sys.f x u - Scalar.toRealMat A *ᵥ (x - toRealVec xs)
      = (sys.f (toRealVec xs) us + Scalar.toRealMat B *ᵥ (u - us))
        + (sys.f x u - (sys.f (toRealVec xs) us + Scalar.toRealMat A *ᵥ (x - toRealVec xs)
          + Scalar.toRealMat B *ᵥ (u - us))) := by abel
  rw [hsplit]
  exact Plus.plus_outer _ _ (Set.add_mem_add (Plus.plus_outer _ _ (Set.add_mem_add
    (Interval.zonotope_contains _ hf₀) hBu)) (Interval.zonotope_contains _ hL))

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
