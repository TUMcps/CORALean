module

public import CORALean.ContSet.Interval.Float.Interval
public import CORALean.ContSet.Zonotope.Float.Operations.Basic
public import CORALean.Global.DetLaplace
public import Mathlib.Data.List.Dedup
public import CORALean.Global.Float.Interfaces
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `checkGuardCut`: the states of reach sets on a hyperplane lie in a claimed enclosure

A guard intersection that maps the start set across a hyperplane `a x = d` returns a zonotope
`c + G β` and computes no intersection. The check accepts it if every point of every given set on
the hyperplane is within `tol` of it in every coordinate, decided exactly over ℚ. The zonotope with
the box of radius `tol` is full-dimensional, so it is the intersection of the slabs of its facet
normals `v`; on each the largest `±v x` over a set cut by the hyperplane is bounded by weak duality,
`±v x ≤ h_Z(±v - t a) + t d` for every number `t`, and the kinks of the right side are tried.

## Inputs
* `tol` – tolerance
* `a` – normal of the hyperplane
* `d` – its offset
* `c` – center of the claimed enclosure
* `G` – its generators
* `Zs` – sets whose cut it has to hold

## Output
* whether the enclosure is accepted
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {m p : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The largest `v x` over the set, error box included, exactly over ℚ. -/
@[step_of HybridAutomaton.checkGuardCut]
def HybridAutomaton.step_supportRat (Z : Zonotope (Vec 𝕋 (m + 1))) (v : Fin (m + 1) → ℚ) : ℚ :=
  (∑ j, v j * ToRat.toRat (Z.c j)) + (∑ g, |∑ j, v j * ToRat.toRat (Z.G g j)|)
    + ∑ j, max (v j * ToRat.toRat (Z.I_error.inf j)) (v j * ToRat.toRat (Z.I_error.sup j))

/-- Whether `v x ≤ b` for the points of `Z` on the hyperplane, by one of the multipliers at which
`t ↦ h_Z(v - t a) + t d` has a kink. -/
@[step_of HybridAutomaton.checkGuardCut]
def HybridAutomaton.step_cutBelow (a : Fin (m + 1) → ℚ) (d : ℚ) (v : Fin (m + 1) → ℚ) (b : ℚ)
    (Z : Zonotope (Vec 𝕋 (m + 1))) : Bool :=
  ((0 :: (List.finRange Z.h).map (fun g => (∑ j, v j * ToRat.toRat (Z.G g j))
        / ∑ j, a j * ToRat.toRat (Z.G g j)))
      ++ (List.finRange (m + 1)).map fun j => v j / a j).any fun t =>
    (HybridAutomaton.step_supportRat Z (fun j => v j - t * a j) + t * d ≤ b : Bool)

/-- Whether the set lies on one side of the hyperplane. -/
@[step_of HybridAutomaton.checkGuardCut]
def HybridAutomaton.step_missesPlane (a : Fin (m + 1) → ℚ) (d : ℚ)
    (Z : Zonotope (Vec 𝕋 (m + 1))) : Bool :=
  (HybridAutomaton.step_supportRat Z a < d
    ∨ HybridAutomaton.step_supportRat Z (fun j => -a j) < -d : Bool)

/-- The generators with those of the box of radius `tol`. -/
@[step_of HybridAutomaton.checkGuardCut]
def HybridAutomaton.step_inflate (tol : ℚ) (G : Fin p → Fin (m + 1) → ℚ) :
    Fin (p + (m + 1)) → Fin (m + 1) → ℚ :=
  Fin.append G fun i j => if i = j then tol else 0

/-- The cross product of the generators of a list. -/
@[step_of HybridAutomaton.checkGuardCut]
def HybridAutomaton.step_cutNormal (W : Fin p → Fin (m + 1) → ℚ) (l : List (Fin p))
    (h : l.length = m) : Fin (m + 1) → ℚ := fun i =>
  (-1) ^ (i : ℕ) * detLaplace m fun a b => W (l.get ⟨b, by omega⟩) (i.succAbove a)


/-- The normal with its first nonzero entry scaled to one, so that equal directions are equal. -/
@[step_of HybridAutomaton.checkGuardCut]
def HybridAutomaton.step_direction (v : Fin (m + 1) → ℚ) : Vector ℚ (m + 1) :=
  match (List.finRange (m + 1)).find? fun i => v i ≠ 0 with
  | some i => Vector.ofFn fun j => v j / v i
  | none => Vector.replicate (m + 1) 0


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Whether every point of every set on `a x = d` is within `tol` of `c + G β`. -/
def HybridAutomaton.checkGuardCut (tol : ℚ) (a : Fin (m + 1) → ℚ) (d : ℚ)
    (c : Fin (m + 1) → ℚ) (G : Fin p → Fin (m + 1) → ℚ)
    (Zs : List (Zonotope (Vec 𝕋 (m + 1)))) : Bool :=
  let W := HybridAutomaton.step_inflate tol G
  -- the sets that reach the hyperplane
  let cuts := Zs.filter fun Z => !HybridAutomaton.step_missesPlane a d Z
  -- the directions of the facet normals, each once
  let directions := ((List.sublistsLen m (List.finRange (p + (m + 1)))).map fun l =>
    if h : l.length = m then
      HybridAutomaton.step_direction (HybridAutomaton.step_cutNormal W l h)
    else Vector.replicate (m + 1) 0).dedup
  (0 < tol : Bool) && directions.all fun v =>
    let r := ∑ k, |∑ i : Fin (m + 1), v[i] * W k i|                       -- radius of the slab
    let o := ∑ i : Fin (m + 1), v[i] * c i                                -- its middle
    cuts.all fun Z => HybridAutomaton.step_cutBelow a d (fun i => v[i]) (o + r) Z
      && HybridAutomaton.step_cutBelow a d (fun i => -v[i]) (-o + r) Z

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
