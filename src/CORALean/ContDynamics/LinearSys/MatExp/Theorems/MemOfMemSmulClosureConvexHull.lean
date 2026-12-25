module

public import CORALean.Global.Tensor
public import Mathlib.Analysis.Convex.Topology

@[expose] public section

/-!
# A smaller multiple of a point of a closed convex hull

If every generator times `cr` lies in a closed convex set `T`, so does every point of the closed
convex hull times a smaller `ct ≥ 0`, when the two multiples agree or the origin is a generator.

## Inputs
* `G` – generating set
* `T` – target set
* `ct` – smaller factor
* `cr` – larger factor
* `y` – point

## Hypotheses
* `hcv` – target convex
* `hcl` – target closed
* `hcr` – larger factor positive
* `hct` – smaller factor nonnegative
* `hle` – factors ordered
* `hG` – the larger multiple of every generator lies in the target
* `h0` – factors agree, or the origin is a generator
* `hy` – point of the scaled hull

## Conclusion
* the point lies in the target
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       25-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Real

open Pointwise

variable {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

/-- A smaller multiple of a point of a hull lies in a closed convex set that holds the larger
multiple of every generator, if the multiples agree or the origin is a generator. -/
theorem MatExp.mem_of_mem_smul_closure_convexHull {G T : Set (Vec ℝ n)}
    (hcv : Convex ℝ T) (hcl : IsClosed T)
    {ct cr : ℝ} (hcr : 0 < cr) (hct : 0 ≤ ct) (hle : ct ≤ cr) (hG : ∀ z ∈ G, cr • z ∈ T)
    (h0 : ct = cr ∨ (0 : Vec ℝ n) ∈ G) {y : Vec ℝ n}
    (hy : y ∈ ct • closure (convexHull ℝ G)) : -- --- CONCL ---
    y ∈ T := by -- --- PROOF ---
  have hK : ∀ z ∈ closure (convexHull ℝ G), cr • z ∈ T := by
    have hpre : closure (convexHull ℝ G) ⊆ (fun z => cr • z) ⁻¹' T :=
      closure_minimal (convexHull_min hG (hcv.linear_preimage (cr • LinearMap.id)))
        (hcl.preimage (continuous_const_smul cr))
    exact fun z hz => hpre hz
  obtain ⟨z, hz, rfl⟩ := hy
  rcases h0 with rfl | h0
  · exact hK z hz
  -- scaled down toward the origin, the point stays in the hull
  have hz' : (ct / cr) • z ∈ closure (convexHull ℝ G) :=
    (convex_convexHull ℝ _).closure.smul_mem_of_zero_mem
      (subset_closure (subset_convexHull ℝ _ h0)) hz
      ⟨div_nonneg hct hcr.le, (div_le_one hcr).mpr hle⟩
  have h := hK _ hz'
  rwa [smul_smul, mul_div_cancel₀ _ hcr.ne'] at h

end CORALean.Real


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
