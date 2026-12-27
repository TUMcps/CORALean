module

public import CORALean.ContDynamics.NonlinearSysDT.Operations.LinReachPolyFloat
public import CORALean.ContDynamics.NonlinearSysDT.Theorems.LinErrorFloatDom
public import CORALean.ContDynamics.NonlinearSysDT.Theorems.LinErrorFloatMem
public import CORALean.ContSet.Conversion.Float.Theorems.IntervalZonotopeContains
public import CORALean.ContSet.Conversion.Float.Theorems.PolyZonotopeZonotopeFoldContains
public import CORALean.ContSet.Interval.Float.Theorems.Basic
public import CORALean.ContSet.Interval.Float.Theorems.MemPoint
public import CORALean.ContSet.PolyZonotope.Float.Theorems.Basic
public import CORALean.ContSet.PolyZonotope.Float.Theorems.MtimesOuter
public import CORALean.ContSet.PolyZonotope.Float.Theorems.OfIndepOuter
public import CORALean.ContSet.PolyZonotope.Float.Theorems.PlusOuter
public import CORALean.ContSet.PolyZonotope.Float.Theorems.ReduceCoraOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.Basic
public import CORALean.ContSet.Zonotope.Float.Theorems.CompactZerosExact
public import CORALean.ContSet.Zonotope.Float.Theorems.MemPointIn
public import CORALean.ContSet.Zonotope.Float.Theorems.MtimesOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.PlusOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.RecenterSubMem
public import CORALean.ContSet.Zonotope.Float.Theorems.ReduceGirardOuter

@[expose] public section

/-!
# The float step from a polynomial zonotope holds the next state

As `linReachFloat_outer`: the affine part of the field maps the deviations into the set of the
affine system, and the error over their zonotope enclosure holds what is left of the field.

## Inputs
* `fm` – float model with third derivatives
* `sys` – the system
* `κ` – tensor order
* `oe` – order the deviations are reduced to for the quadratic map
* `ρ` – order of the reachable sets
* `order` – the order of equal exponent columns
* `U` – the inputs
* `R` – the states
* `S` – the result of the step
* `x` – a state
* `u` – an input of the inputs' set

## Hypotheses
* `h` – the model encloses the system
* `hS` – the step succeeded
* `hx` – the state lies in its set
* `hu` – the input lies in its set

## Conclusion
* the next state lies in the result
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float SoundFloatArithmetic ContSet ContSetLike

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

omit [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] in
/-- What the step stores of the Jacobians is what the error is taken with. -/
private theorem aux_mat {k l : ℕ} (M : Mat 𝕋 k l) : (Interval.point M).materialiseMat.inf = M := by
  rw [Interval.materialiseMat_eq]
  rfl

/-- The affine part and the remainder add up to the field. -/
private theorem aux_split {f f₀ a b : Vec ℝ n} : f = (a + (b + f₀)) + (f - (f₀ + a + b)) := by
  abel

/-- A sum of members lies in the sum of the polynomial zonotopes. -/
private theorem aux_add_mem {P₁ P₂ : PolyZonotope (Vec 𝕋 n)} {x y : Vec ℝ n} (hx : x ∈ P₁.toSet)
    (hy : y ∈ P₂.toSet) : x + y ∈ (P₁ ⊞ P₂).toSet :=
  Plus.plus_outer (S := PolyZonotope (Vec 𝕋 n)) _ _ (Set.add_mem_add hx hy)


-- =======================================  MAIN THEOREM  ======================================= --

theorem NonlinearSysDT.linReachPolyFloat_outer {fm : NonlinearSys.FloatThirdModel 𝕋 n m}
    {sys : NonlinearSys n m} (h : fm.Encloses sys) {κ oe ρ : ℕ}
    {order : ℕ → Array (Array ℕ) → Array ℕ} {U : Zonotope (Vec 𝕋 m)}
    {R : PolyZonotope (Vec 𝕋 n)} {S : (PolyZonotope (Vec 𝕋 n) × List ℕ) × Zonotope (Vec 𝕋 n)}
    (hS : S ∈ NonlinearSysDT.linReachPolyFloat fm κ oe ρ order U R) {x : Vec ℝ n} {u : Vec ℝ m}
    (hx : x ∈ R.toSet) (hu : u ∈ U.toSet) : -- --- CONCL ---
    sys.f x u ∈ S.1.1.toSet := by -- --- PROOF ---
  simp only [NonlinearSysDT.linReachPolyFloat, aux_mat, Interval.materialise_eq,
    Zonotope.materialise_eq, PolyZonotope.materialise_eq, Option.mem_def,
    Option.map_eq_some_iff] at hS
  obtain ⟨E, hE, rfl⟩ := hS
  -- the deviations from the points
  have hxD : x - toRealVec R.c
      ∈ (R ⊞ (Zonotope.pointIn (Interval.point (-R.c))).ofIndep).toSet := by
    rw [sub_eq_add_neg, show -toRealVec R.c = toRealVec (-R.c) from
      funext fun i => (toReal_neg (R.c i)).symm]
    exact aux_add_mem hx (Zonotope.ofIndep_outer _ (Zonotope.mem_pointIn (Interval.point (-R.c))
      (Interval.mem_point (α := Vec 𝕋 n) (-R.c))))
  have huD := Zonotope.sub_center_mem_recenter hu
  -- the field at the point lies in the box of the model
  have hD := NonlinearSysDT.linErrorFloat_dom hE
  have hf₀ := Interval.zonotope_contains _ (h.f_mem _ _ hD _ (Interval.mem_point (α := Vec 𝕋 n) R.c)
    _ (Interval.mem_point (α := Vec 𝕋 m) U.c))
  rw [← Zonotope.compactZeros_exact] at hf₀
  have he := NonlinearSysDT.linErrorFloat_mem h hE (PolyZonotope.zonotopeFold_contains _ hxD) huD
  refine PolyZonotope.reduceCora_outer _ _ _ ?_
  rw [aux_split (f := sys.f x u)]
  exact aux_add_mem (aux_add_mem (PolyZonotope.mtimes_outer _ _ ⟨_, hxD, rfl⟩)
    (Zonotope.ofIndep_outer _ (Plus.plus_outer (S := Zonotope (Vec 𝕋 n)) _ _
      (Set.add_mem_add (Zonotope.mtimes_outer _ _ ⟨_, huD, rfl⟩) hf₀))))
    (Zonotope.ofIndep_outer _ he)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
