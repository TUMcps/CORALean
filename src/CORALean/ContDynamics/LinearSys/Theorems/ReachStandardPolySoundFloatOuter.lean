module

public import CORALean.ContDynamics.LinearSys.Operations.ReachStandardPolySoundFloat
public import CORALean.ContDynamics.LinearSys.Theorems.ReachStandardSoundFloatOuterAt
public import CORALean.ContDynamics.LinearSys.Theorems.VerifyZonoPolyZonotopeFiber
public import CORALean.ContDynamics.LinearSys.Theorems.VerifyZonoToSetAtAppend

@[expose] public section

/-!
# The standard reach from a polynomial zonotope holds every output

The run from the zonotope of all generators holds every output at the coefficients of its initial
state (`LinearSys.reachStandardSoundFloat_outer_at`, [1]'s recurrence with proved steps). The
coefficients of the dependent generators are the monomials of the factors, which are in `[-1, 1]`
with them. So the sets hold the output at the same factors as its initial state: the dependence on
the initial set is kept over the run.

## Inputs
* `sys` – linear system, its `A` the system matrix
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

## Hypotheses
* none

## Conclusion
* there are `N` pairs of sets, and for every initial state `c + Σᵢ (∏ₖ aₖ^Eₖᵢ) Gᵢ + G_I β` the sets
  of the step `j` hold every output over `[j Δt, (j + 1) Δt]` and at `(j + 1) Δt` at the factors `a`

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

open CORALean.Float SoundFloatArithmetic Matrix NormedSpace

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m k p q r h : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A monomial of factors in `[-1, 1]` is in `[-1, 1]`. -/
private theorem LinearSys.aux_monomial (E : Fin r → Fin h → ℕ) {a : Fin r → ℝ}
    (ha : ∀ k, |a k| ≤ 1) (l : Fin h) : |Real.PolyZonotope.monomial E a l| ≤ 1 := by
  rw [Real.PolyZonotope.monomial, Finset.abs_prod]
  exact Finset.prod_le_one (fun k _ => abs_nonneg _) fun k _ => by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (ha k)


-- =======================================  MAIN THEOREM  ======================================= --

/-- The standard reach from a polynomial zonotope holds every output of `ẋ = Ax + Bu`, `y = Cx`
under inputs `u(t) ∈ ⟨u_c, G_U⟩`, at the factors of its initial state. -/
theorem LinearSys.reachStandardPolySoundFloat_outer (sys : LinearSys 𝕋 n) {c : Vec 𝕋 n}
    {G : Mat 𝕋 n h} {E : Fin r → Fin h → ℕ} {GI : Mat 𝕋 n m} {Bm : Mat 𝕋 n k} {uc : Vec 𝕋 k}
    {GU : Mat 𝕋 k p} {C : Mat 𝕋 q n} {cert : Option (Mat 𝕋 n n × Mat 𝕋 n n × 𝕋 × 𝕋)}
    {speed : Bool} {Δt : 𝕋} {ρ N : ℕ} : -- --- CONCL ---
    ∀ sets ∈ LinearSys.reachStandardPolySoundFloat sys.A c G E GI Bm uc GU C cert speed Δt ρ N,
      sets.length = N ∧ ∀ (j : ℕ) (hj : j < sets.length),
        ∃ (h1 : sets[j].1.p = r) (h2 : sets[j].2.p = r),
        ∀ a : Fin r → ℝ, (∀ k, |a k| ≤ 1) → ∀ β : Fin m → ℝ, (∀ i, |β i| ≤ 1) →
        ∀ t ∈ Set.Icc (j * toReal Δt) ((j + 1) * toReal Δt), ∀ y ∈ sys.inputReach (S := ExactSet)
          ((fun β => toRealMat Bm *ᵥ (toRealVec uc + toRealMat GU *ᵥ β)) '' Set.Icc (-1) 1) t,
          let x := exp (t • toRealMat sys.A) *ᵥ (toRealVec c
            + toRealMat G *ᵥ Real.PolyZonotope.monomial E a + toRealMat GI *ᵥ β) + y
          toRealMat C *ᵥ x ∈ sets[j].1.fiber (a ∘ Fin.cast h1) ∧
            (t = (j + 1) * toReal Δt →
              toRealMat C *ᵥ x ∈ sets[j].2.fiber (a ∘ Fin.cast h2)) := by -- --- PROOF ---
  intro sets h
  obtain ⟨S, hS, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_def.mp h)
  obtain ⟨hlen, hall⟩ := sys.reachStandardSoundFloat_outer_at S (Option.mem_def.mpr hS)
  refine ⟨by rw [List.length_map, hlen], fun j hj => ?_⟩
  have hj' : j < S.length := by simpa using hj
  -- the pair of the step, read as polynomial zonotopes
  have hW : (S.map fun S => (S.1.polyZonotope E, S.2.polyZonotope E))[j]
    = (S[j].1.polyZonotope E, S[j].2.polyZonotope E) := List.getElem_map _
  generalize (S.map fun S => (S.1.polyZonotope E, S.2.polyZonotope E))[j] = W at hW
  subst hW
  refine ⟨rfl, rfl, fun a ha β hβ t ht y hy => ?_⟩
  -- the coefficients: the monomials, then those of the independent generators
  have hb : ∀ i, |Fin.append (Real.PolyZonotope.monomial E a) β i| ≤ 1 := fun i => by
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact LinearSys.aux_monomial E ha i
    | right i => rw [Fin.append_right]; exact hβ i
  have hsplit : toRealMat (fun i => Fin.append (G i) (GI i))
      *ᵥ Fin.append (Real.PolyZonotope.monomial E a) β
        = toRealMat G *ᵥ Real.PolyZonotope.monomial E a + toRealMat GI *ᵥ β := by
    funext i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_add, toRealMat]
  obtain ⟨h1, h2⟩ := hall j hj' _ hb t ht y hy
  rw [hsplit, ← add_assoc] at h1 h2
  -- the independent coefficients forgotten, the others read as the fiber
  have hfib : ∀ Z : LinearSys.VerifyZono 𝕋 q, ∀ x ∈ Z.toSetAt
      (List.ofFn (Fin.append (Real.PolyZonotope.monomial E a) β)),
      x ∈ (Z.polyZonotope E).fiber a := fun Z x hx => by
    rw [List.ofFn_fin_append] at hx
    exact Z.toSetAt_subset_fiber E a (Z.toSetAt_append_subset _
      (by simpa [List.mem_ofFn] using hβ) hx)
  exact ⟨hfib _ _ h1, fun hte => hfib _ _ (h2 hte)⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
