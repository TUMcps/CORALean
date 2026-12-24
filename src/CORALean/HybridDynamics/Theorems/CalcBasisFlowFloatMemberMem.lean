module

public import CORALean.HybridDynamics.Operations.CalcBasisFlowFloat
public import CORALean.HybridDynamics.Theorems.ZonoGirardMemberFloatMem

@[expose] public section

/-!
# The guard intersection in the `'flow'` basis holds every state on the guard

The basis `Location.calcBasisFlowFloat` is computed in the scalar's own arithmetic, so its columns
are orthonormal up to rounding only. The member of the guard intersection built in it still holds
every state of the crossing sets on the guard, for any basis, because it adds the defect of the
basis to the box.

## Inputs
* `p` – steps of the square root
* `A` – the flow's matrix
* `u` – the center of its input
* `Rp` – the sets that the basis is taken from
* `hyp` – the guard's normal and offset, none for another guard
* `R₀` – the start set
* `Rs` – the sets of the crossing
* `nv` – the guard's normal
* `γ` – the guard's offset
* `R` – a set of the crossing
* `x` – a state

## Hypotheses
* `hR` – the set is among the given ones
* `hx` – the state lies in it
* `hg` – the state lies on the guard

## Conclusion
* the state lies in the member of every basis that the operation returns
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float CORALean.Float.FloatOps CORALean.Float.SoundFloatArithmetic Matrix

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

/-- The guard intersection in the `'flow'` basis holds every state on the guard. -/
theorem Location.calcBasisFlowFloat_zonoGirardMember_mem (p : ℕ) (A : Mat 𝕋 n n) (u : Vec 𝕋 n)
    (Rp : List (Zonotope (Vec 𝕋 n))) (hyp : Option (Vec 𝕋 n × 𝕋)) (R₀ : Zonotope (Vec 𝕋 n))
    (Rs : List (Zonotope (Vec 𝕋 n))) (nv : Vec 𝕋 n) (γ : 𝕋) {R : Zonotope (Vec 𝕋 n)}
    (hR : R ∈ R₀ :: Rs) {x : Vec ℝ n} (hx : x ∈ R.toSet)
    (hg : x ⬝ᵥ toRealVec nv = toReal γ) :
    ∀ B ∈ Location.calcBasisFlowFloat p A u Rp hyp,
      x ∈ (Location.zonoGirardMemberFloat B R₀ Rs nv γ).toSet :=
  fun B _ => Location.zonoGirardMemberFloat_mem B R₀ Rs nv γ hR hx hg

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
