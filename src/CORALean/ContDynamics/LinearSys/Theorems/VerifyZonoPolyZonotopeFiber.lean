module

public import CORALean.ContDynamics.LinearSys.Definitions.Basic
public import CORALean.ContDynamics.LinearSys.Operations.VerifyZonoPolyZonotope
public import CORALean.ContSet.PolyZonotope.Float.Definitions.Fiber

@[expose] public section

/-!
# A zonotope at given coefficients is a fiber of its polynomial zonotope

The points of the zonotope whose first coefficients are the monomials of `a` are the points of
`LinearSys.VerifyZono.polyZonotope` at the factors `a`, up to the box, which is its error box.

## Inputs
* `Z` – float zonotope with a box
* `E` – exponents, one column per dependent generator
* `a` – value of the dependent factors

## Hypotheses
* none

## Conclusion
* the set of `Z` at the monomials of `a` lies in the fiber of the polynomial zonotope at `a`
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {q r h : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A point spanned by a list of generators by its coefficients. -/
private theorem LinearSys.aux_genSet : -- --- CONCL ---
    ∀ (G : List (Vec 𝕋 q)) (y : Vec ℝ q), y ∈ LinearSys.verifyZonoGenSet (G.map toRealVec) →
      ∃ γ : Fin G.length → ℝ, (∀ j, |γ j| ≤ 1) ∧
        y = ∑ j, γ j • toRealVec (G.get j) := by -- --- PROOF ---
  intro G
  induction G with
  | nil => exact fun y hy => ⟨Fin.elim0, fun j => j.elim0, by simpa using (show y = 0 from hy)⟩
  | cons g G ih =>
    rintro y ⟨β, hβ, z, hz, rfl⟩
    obtain ⟨γ, hγ, rfl⟩ := ih z hz
    refine ⟨Fin.cons β γ, fun j => ?_, ?_⟩
    · induction j using Fin.cases with
      | zero => exact hβ
      | succ j => exact hγ j
    · exact (Fin.sum_univ_succ (n := G.length) fun j : Fin (G.length + 1) =>
        (Fin.cons β γ : Fin (G.length + 1) → ℝ) j • toRealVec ((g :: G).get j)).symm

/-- A point at first coefficients `μ`: `μ` on the first generators, coefficients on the rest. -/
private theorem LinearSys.aux_genAt : -- --- CONCL ---
    ∀ {h : ℕ} (μ : Fin h → ℝ) (G : List (Vec 𝕋 q)) (y : Vec ℝ q),
      y ∈ LinearSys.verifyZonoGenAt (List.ofFn μ) (G.map toRealVec) →
      ∃ γ : Fin (G.drop h).length → ℝ, (∀ j, |γ j| ≤ 1) ∧
        y = ∑ l : Fin h, μ l • toRealVec (G.getD l fun _ => zero)
          + ∑ j, γ j • toRealVec ((G.drop h).get j) := by -- --- PROOF ---
  intro h
  induction h with
  | zero =>
    intro μ G y hy
    rw [List.ofFn_zero] at hy
    obtain ⟨γ, hγ, rfl⟩ := LinearSys.aux_genSet G y hy
    exact ⟨γ, hγ, by rw [Fin.sum_univ_zero, zero_add]; rfl⟩
  | succ h ih =>
    intro μ G y hy
    rw [List.ofFn_succ] at hy
    cases G with
    | nil => exact absurd hy (Set.notMem_empty y)
    | cons g G =>
      -- the first generator with its coefficient, the rest by induction
      obtain ⟨z, hz, rfl⟩ := hy
      obtain ⟨γ, hγ, rfl⟩ := ih (fun l => μ l.succ) G z hz
      refine ⟨γ, hγ, ?_⟩
      rw [Fin.sum_univ_succ, add_assoc]
      rfl


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearSys.VerifyZono.toSetAt_subset_fiber (Z : LinearSys.VerifyZono 𝕋 q)
    (E : Fin r → Fin h → ℕ) (a : Fin r → ℝ) : -- --- CONCL ---
    Z.toSetAt (List.ofFn (Real.PolyZonotope.monomial E a))
      ⊆ (Z.polyZonotope E).fiber a := by -- --- PROOF ---
  rintro x ⟨y, hy, e, he, rfl⟩
  obtain ⟨γ, hγ, rfl⟩ := LinearSys.aux_genAt _ _ _ hy
  refine ⟨γ, hγ, e, fun i => ?_, ?_⟩
  · -- the box is the error box
    obtain ⟨h1, h2⟩ := abs_le.1 (he i)
    exact ⟨(toReal_neg (Z.r i)).trans_le h1, h2⟩
  · funext i
    simp only [LinearSys.VerifyZono.polyZonotope, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, toRealVec]
    rw [← add_assoc]
    congr 2
    · congr 1
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    · exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
