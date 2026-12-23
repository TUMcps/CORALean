module

public import CORALean.ContDynamics.LinearSys.Theorems.ReachStandardSoundFloatOuterAt
public import CORALean.ContDynamics.LinearSys.Theorems.VerifyZonoToSetAtAppend

@[expose] public section

/-!
# The sound standard reach encloses every output of the system

[1]'s recurrence in floats. The state after every step encloses the system at its end
(`LinearSys.verifyZonoStepFloat_sound`), and the reduction keeps that, since the box holds the
generators that leave. So the set over a step holds every output over it, and the set at its end
every output there, whatever the order, the certificate and the rounding are.

## Inputs
* `sys` – linear system, its `A` the system matrix
* `c` – float center of the initial set
* `G` – float generators of the initial set
* `Bm` – float input matrix
* `uc` – float center of the input set
* `GU` – float generators of the input set
* `C` – float output matrix
* `cert` – Lyapunov certificate `(P, L, a, σ)` of `A`, if any
* `speed` – whether the curvature of a step is bounded from the speed `A x + u`
* `Δt` – float step size
* `ρ` – order of the varying input's solution
* `N` – number of steps

## Hypotheses
* none

## Conclusion
* there are `N` pairs of sets, and the sets of the step `j` hold every output over
  `[j Δt, (j + 1) Δt]` and at `(j + 1) Δt`

## References

* [1] [A. Girard. "Reachability of Uncertain Linear Systems Using Zonotopes". Hybrid Systems:
      Computation and Control,
      2005.](../../../../../references/2005/girard-hscc-reachability-zonotopes.md)
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic Matrix NormedSpace

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m k p q : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

/-- The standard reach holds every output of `ẋ = Ax + Bu`, `y = Cx` from `⟨c, G⟩` under inputs
`u(t) ∈ ⟨u_c, G_U⟩`: over the step `j` in its first set, at the end of the step in its second. -/
theorem LinearSys.reachStandardSoundFloat_outer (sys : LinearSys 𝕋 n) {c : Vec 𝕋 n}
    {G : Mat 𝕋 n m} {Bm : Mat 𝕋 n k} {uc : Vec 𝕋 k} {GU : Mat 𝕋 k p} {C : Mat 𝕋 q n}
    {cert : Option (Mat 𝕋 n n × Mat 𝕋 n n × 𝕋 × 𝕋)} {speed : Bool} {Δt : 𝕋}
    {ρ N : ℕ} : -- --- CONCL ---
    ∀ sets ∈ LinearSys.reachStandardSoundFloat sys.A c G Bm uc GU C cert speed Δt ρ N,
      sets.length = N ∧ ∀ (j : ℕ) (hj : j < sets.length), ∀ b : Fin m → ℝ, (∀ i, |b i| ≤ 1) →
        ∀ t ∈ Set.Icc (j * toReal Δt) ((j + 1) * toReal Δt), ∀ y ∈ sys.inputReach (S := ExactSet)
          ((fun β => toRealMat Bm *ᵥ (toRealVec uc + toRealMat GU *ᵥ β)) '' Set.Icc (-1) 1) t,
          let x := exp (t • toRealMat sys.A) *ᵥ (toRealVec c + toRealMat G *ᵥ b) + y
          toRealMat C *ᵥ x ∈ sets[j].1.toSet ∧
            (t = (j + 1) * toReal Δt → toRealMat C *ᵥ x ∈ sets[j].2.toSet) := by -- --- PROOF ---
  intro sets h
  obtain ⟨hlen, hall⟩ := sys.reachStandardSoundFloat_outer_at sets h
  refine ⟨hlen, fun j hj b hb t ht y hy => ?_⟩
  -- the sets at `b` lie in the sets
  have hbl : ∀ β ∈ List.ofFn b, |β| ≤ 1 := by simpa [List.mem_ofFn] using hb
  obtain ⟨h1, h2⟩ := hall j hj b hb t ht y hy
  exact ⟨LinearSys.VerifyZono.toSetAt_append_subset _ [] hbl h1,
    fun hte => LinearSys.VerifyZono.toSetAt_append_subset _ [] hbl (h2 hte)⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
