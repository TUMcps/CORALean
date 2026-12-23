module

public import CORALean.ContDynamics.LinearSys.Operations.ReachStandardSoundFloat
public import CORALean.ContDynamics.LinearSys.Operations.VerifyZonoPolyZonotope

@[expose] public section

/-!
# `LinearSys.reachStandardPolySoundFloat`, the standard reach from a polynomial zonotope

`LinearSys.reachStandardSoundFloat` ([1]'s recurrence with proved steps) from the zonotope of the
generators `[G G_I]`, its sets read as polynomial zonotopes: the first generators of every set are
those of the initial set, carried to the time of the set, so they keep the exponents and the factors
of the initial set over the whole run. All others are independent: the initial set's `G_I`, the
curvature of a step, the varying input; only the input's are reduced.

## Inputs
* `A` – float system matrix
* `c` – float center of the initial set
* `G` – float dependent generators of the initial set
* `E` – exponents of the dependent factors
* `GI` – float independent generators of the initial set
* `Bm` – float input matrix
* `uc` – float center of the input set
* `GU` – float generators of the input set
* `C` – float output matrix
* `cert` – Lyapunov certificate `(P, L, a, σ)` of `A`, if any
* `speed` – whether the curvature of a step is bounded from the speed `A x + u`
* `Δt` – float step size
* `ρ` – order of the varying input's solution
* `N` – number of steps

## Output
* per step the output set over it and at its end, both over the factors of the initial set; none if
  an enclosure is not computed

## References

* [1] [A. Girard. "Reachability of Uncertain Linear Systems Using Zonotopes". Hybrid Systems:
      Computation and Control,
      2005.](../../../../../references/2005/girard-hscc-reachability-zonotopes.md)
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m k p q r h : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The output sets over the `N` steps of size `Δt` and at their ends. -/
def LinearSys.reachStandardPolySoundFloat (A : Mat 𝕋 n n) (c : Vec 𝕋 n) (G : Mat 𝕋 n h)
    (E : Fin r → Fin h → ℕ) (GI : Mat 𝕋 n m) (Bm : Mat 𝕋 n k) (uc : Vec 𝕋 k) (GU : Mat 𝕋 k p)
    (C : Mat 𝕋 q n) (cert : Option (Mat 𝕋 n n × Mat 𝕋 n n × 𝕋 × 𝕋)) (speed : Bool) (Δt : 𝕋)
    (ρ N : ℕ) : Option (List (PolyZonotope (Vec 𝕋 q) × PolyZonotope (Vec 𝕋 q))) :=
  -- the zonotope of all generators, the dependent ones first
  (LinearSys.reachStandardSoundFloat A c (fun i => Fin.append (G i) (GI i)) Bm uc GU C cert speed Δt
    ρ N).map fun sets => sets.map fun S => (S.1.polyZonotope E, S.2.polyZonotope E)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
