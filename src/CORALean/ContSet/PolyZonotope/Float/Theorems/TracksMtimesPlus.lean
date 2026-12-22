module

public import CORALean.ContSet.PolyZonotope.Float.Definitions.Tracks
public import CORALean.ContSet.PolyZonotope.Float.Theorems.ContainsAtMtimes
public import CORALean.ContSet.PolyZonotope.Float.Theorems.ContainsAtPlusOfIndep
public import CORALean.ContSet.PolyZonotope.Float.Theorems.MemToSetIffContainsAt
public import CORALean.ContSet.Conversion.Float.Theorems.IntervalZonotopeContains

@[expose] public section

/-!
# A linear map plus an independent box keeps the generators in front

`Zonotope.tracks_mtimes_plus` on polynomial zonotopes: the map keeps every factor value
(`containsAt_mtimes`), the box joins as independent generators after those of the set
(`containsAt_plus_ofIndep`). So a map that is a linear map plus a point of the box at each point of
`X` is tracked.

## Inputs
* `M` – matrix
* `B` – box
* `X` – polynomial zonotope
* `f` – map

## Hypotheses
* `hf` – the map differs from the linear map by a point of the box, on every point of `X`

## Conclusion
* the sum of the image and the box tracks the map over the polynomial zonotope
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem PolyZonotope.tracks_mtimes_plus (M : Mat 𝕋 m n) (B : Interval (Vec 𝕋 m))
    (X : PolyZonotope (Vec 𝕋 n)) {f : Vec ℝ n → Vec ℝ m}
    (hf : ∀ x ∈ X.toSet, (fun i => f x i - (toRealMat M *ᵥ x) i) ∈ B.toSet) : -- --- CONCL ---
    X.Tracks ((PolyZonotope.mtimes M X).plus B.zonotope.ofIndep) f := by -- --- PROOF ---
  refine ⟨rfl, Nat.le_add_right _ _, fun a β x ha hx => ?_⟩
  obtain ⟨γ, hγ⟩ := PolyZonotope.containsAt_plus_ofIndep (PolyZonotope.containsAt_mtimes M ha hx)
    (Interval.zonotope_contains B (hf x (PolyZonotope.mem_toSet_iff_containsAt.mpr ⟨a, β, ha, hx⟩)))
  refine ⟨a, Fin.append β γ, ha, fun l => ?_, fun j => Fin.append_left β γ j, ?_⟩
  · exact Real.PolyZonotope.monomial_plusE_left X.E B.zonotope.ofIndep.E a l
  · convert hγ using 1
    funext i
    simp

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
