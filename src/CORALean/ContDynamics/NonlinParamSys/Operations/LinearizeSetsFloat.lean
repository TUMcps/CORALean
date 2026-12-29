module

public import CORALean.ContDynamics.NonlinearSys.Definitions.FloatHessModel
public import CORALean.ContSet.Interval.Float.Operations.Basic
public import CORALean.ContSet.Interval.Float.Operations.MaterialiseMat
public import CORALean.ContSet.Zonotope.Float.Operations.MaterialiseMat
public import CORALean.ContSet.Zonotope.Float.Operations.OfEntryBoundsMat
public import CORALean.Global.StepOf

@[expose] public section

/-!
# The linearization over a box of parameters

CORA's `nonlinParamSys/linearize` [1] for any `f(x, u, p)`: the matrices `[∂f/∂x f]` and `∂f/∂u` at
the point `(x✱, u✱)` over all parameters `p ∈ P`. Each entry is its value at `p✱` and one
generator per parameter, the middle of the range of its derivative times the radius of the
parameter; what the derivative varies around that middle is one more generator of the entry alone.
`∂f/∂x` and `f` share the generators of the parameters. CORA's split `f(x, u, 0)`, `f(x, u, eᵢ)`
holds for `f` affine in `p` only (`linReachCora_misses_counterexample`).

## Inputs
* `fm` – float Hessian model of `f(x, (u, p))`
* `xs` – state of the expansion point
* `us` – input of the expansion point
* `ps` – parameter of the expansion point
* `P` – parameter box

## Output
* the sets of `[∂f/∂x f]` and of `∂f/∂u`

## References

* [1] [M. Althoff, O. Stursberg and M. Buss. "Reachability Analysis of Nonlinear Systems with
      Uncertain Parameters using Conservative Linearization". Proceedings of the IEEE Conference on
      Decision and Control,
      2008.](../../../../../references/2008/althoff-cdc-conservative-linearization.md)
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m q a b : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The set of a matrix whose value at the center of the parameters lies in `C` and whose
derivative by the parameter `k` lies in `D k`, the parameter within `radii k` of its center. -/
@[step_of NonlinParamSys.linearizeSetsFloat]
def NonlinParamSys.step_entrySets (C : Interval (Mat 𝕋 a b)) (D : Fin q → Interval (Mat 𝕋 a b))
    (radii : Vec 𝕋 q) : Zonotope (Mat 𝕋 a b) :=
  -- the middles of the ranges and what they leave, over all parameters
  let D := Vector.ofFn fun k => (D k).materialiseMat
  let mid := fun k i j => half (addDown ((D.get k).inf i j) ((D.get k).sup i j))
  let rad := fun k i j => maximum (subUp ((D.get k).sup i j) (mid k i j))
    (subUp (mid k i j) ((D.get k).inf i j))
  let rest := (Interval.point fun i j => (List.finRange q).foldl
    (fun s k => addUp s (mulUp (rad k i j) (radii k))) zero : Interval (Mat 𝕋 a b)).materialiseMat
  let entries := (List.finRange a).flatMap fun i => ((List.finRange b).filter fun j =>
    !le (rest.sup i j) zero).map (Prod.mk i)
  -- one generator per parameter, then one per entry with a rest
  let own := fun (l : Fin entries.length) i j => if (i, j) = entries[l] then rest.sup i j else zero
  (Zonotope.ofEntryBoundsMat C.inf C.sup
    (Fin.append (fun k i j => mulDown (mid k i j) (radii k)) own)
    (Fin.append (fun k i j => mulUp (mid k i j) (radii k)) own)
    (Interval.point fun _ _ => zero)).materialiseMat


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The sets of `[∂f/∂x f]` and `∂f/∂u` at `(xs, us)` over the parameters `P`. -/
def NonlinParamSys.linearizeSetsFloat (fm : NonlinearSys.FloatHessModel 𝕋 n (m + q))
    (xs : Vec 𝕋 n) (us : Vec 𝕋 m) (ps : Vec 𝕋 q) (P : Interval (Vec 𝕋 q)) :
    Zonotope (Mat 𝕋 n (n + 1)) × Zonotope (Mat 𝕋 n m) :=
  let X := Interval.point xs
  let U := Interval.append (Interval.point us) P                    -- u✱ and all parameters
  let V := Interval.point (Fin.append us ps)                        -- u✱ and their center
  let radii : Vec 𝕋 q := fun k => maximum (subUp (P.sup k) (ps k)) (subUp (ps k) (P.inf k))
  -- 1. the values at the center: `[∂f/∂x f]` and `∂f/∂u`
  let f₀ := fm.f X V
  let Jx := fm.jacX X V
  let Ju := fm.jacU X V
  let join := fun (A : Mat 𝕋 n n) (v : Vec 𝕋 n) =>
    (fun i => Fin.append (A i) fun _ : Fin 1 => v i : Mat 𝕋 n (n + 1))
  -- 2. their derivatives by the parameters over `P`
  let Jp := fm.jacU X U
  let H := Vector.ofFn (fm.hess X U)
  let p := fun k : Fin q => Fin.natAdd n (Fin.natAdd m k)           -- the variable `p_k`
  let Dx := fun k => (⟨join (fun i j => (H.get i).inf (Fin.castAdd (m + q) j) (p k))
      (fun i => Jp.inf i (Fin.natAdd m k)),
    join (fun i j => (H.get i).sup (Fin.castAdd (m + q) j) (p k))
      (fun i => Jp.sup i (Fin.natAdd m k))⟩ : Interval (Mat 𝕋 n (n + 1)))
  let Du := fun k => (⟨fun i j => (H.get i).inf (Fin.natAdd n (Fin.castAdd q j)) (p k),
    fun i j => (H.get i).sup (Fin.natAdd n (Fin.castAdd q j)) (p k)⟩ : Interval (Mat 𝕋 n m))
  -- 3. the sets
  (NonlinParamSys.step_entrySets ⟨join Jx.inf f₀.inf, join Jx.sup f₀.sup⟩ Dx radii,
    NonlinParamSys.step_entrySets ⟨fun i j => Ju.inf i (Fin.castAdd q j),
      fun i j => Ju.sup i (Fin.castAdd q j)⟩ Du radii)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
