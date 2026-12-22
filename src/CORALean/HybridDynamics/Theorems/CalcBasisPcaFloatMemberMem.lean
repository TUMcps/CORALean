module

public import CORALean.HybridDynamics.Operations.CalcBasisPcaFloat
public import CORALean.HybridDynamics.Theorems.ZonoGirardMemberFloatMem

@[expose] public section

/-!
# The `'pca'` basis gives a sound guard intersection

`Location.calcBasisPcaFloat`'s columns are orthonormal up to rounding only. Soundness asks nothing
of a basis: the guard intersection in this one (`Location.zonoGirardMemberFloat`) holds every state
of a reach set that lies on the guard, at every sound dtype (`zonoGirardMemberFloat_mem`).

## Inputs
* `p` – steps of the square root
* `Rp` – reach sets the basis is computed from
* `hyp` – the hyperplane guard's normal, none for another guard
* `R₀` – initial zonotope
* `Rs` – reach sets
* `nv` – guard normal
* `γ` – guard offset
* `R` – reach set
* `x` – state

## Hypotheses
* `hR` – the reach set is among the given ones
* `hx` – state lies in the reach set
* `hg` – state lies on the guard

## Conclusion
* state lies in the member of the `'pca'` basis
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float CORALean.Float.FloatOps CORALean.Float.SoundFloatArithmetic Matrix

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

/-- The guard intersection in the `'pca'` basis holds every state on the guard. -/
theorem Location.calcBasisPcaFloat_zonoGirardMember_mem (p : ℕ) (Rp : List (Zonotope (Vec 𝕋 n)))
    (hyp : Option (Vec 𝕋 n)) (R₀ : Zonotope (Vec 𝕋 n)) (Rs : List (Zonotope (Vec 𝕋 n)))
    (nv : Vec 𝕋 n) (γ : 𝕋) {R : Zonotope (Vec 𝕋 n)} (hR : R ∈ R₀ :: Rs) {x : Vec ℝ n}
    (hx : x ∈ R.toSet) (hg : x ⬝ᵥ toRealVec nv = toReal γ) :
    x ∈ (Location.zonoGirardMemberFloat (Location.calcBasisPcaFloat p Rp hyp) R₀ Rs nv γ).toSet :=
  Location.zonoGirardMemberFloat_mem _ R₀ Rs nv γ hR hx hg

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
