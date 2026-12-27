module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

@[expose] public section

/-!
# The derivative of a maximum over a compact set

Danskin's theorem in one parameter: where a family `G θ` has derivatives `D θ` at `t`, uniformly in
`θ` and continuous in it, and all the maximizers of `G · t` share one derivative `d`, the maximum
has the derivative `d`. Away from the maximizers' derivative the family stays below the maximum by a
gap.

## Inputs
* `α` – the space of the set
* `K` – the compact set
* `G` – the family
* `D` – its derivatives
* `t` – where the maximum is differentiated
* `d` – the derivative at the maximizers

## Hypotheses
* `hK` – the set is compact
* `hne` – it is not empty
* `hG` – the family is continuous on it, at every parameter
* `hD` – the derivatives are continuous on it
* `hGD` – they are derivatives, uniformly
* `hmax` – every maximizer has the derivative `d`

## Conclusion
* the maximum has the derivative `d`
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- =======================================  MAIN THEOREM  ======================================= --

theorem hasDerivAt_sSup {α : Type} [TopologicalSpace α] {K : Set α} (hK : IsCompact K)
    (hne : K.Nonempty) {G : α → ℝ → ℝ} {D : α → ℝ} {t d : ℝ}
    (hG : ∀ s, ContinuousOn (G · s) K) (hD : ContinuousOn D K)
    (hGD : ∀ ε > 0, ∀ᶠ s in nhds t, ∀ θ ∈ K, |G θ s - G θ t - D θ * (s - t)| ≤ ε * |s - t|)
    (hmax : ∀ θ ∈ K, (∀ η ∈ K, G η t ≤ G θ t) → D θ = d) : -- --- CONCL ---
    HasDerivAt (fun s => sSup ((G · s) '' K)) d t := by -- --- PROOF ---
  have hle : ∀ s, ∀ θ ∈ K, G θ s ≤ sSup ((G · s) '' K) := fun s θ hθ =>
    le_csSup (hK.image_of_continuousOn (hG s)).bddAbove ⟨θ, hθ, rfl⟩
  have hex : ∀ s, ∃ θ ∈ K, sSup ((G · s) '' K) = G θ s := fun s => by
    obtain ⟨θ, hθ, h⟩ := (hK.image_of_continuousOn (hG s)).sSup_mem (hne.image _)
    exact ⟨θ, hθ, h.symm⟩
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  -- a maximizer at `t`, and a bound of the derivatives' distance from `d`
  obtain ⟨θ₀, hθ₀, h₀⟩ := hex t
  have hd₀ : D θ₀ = d := hmax θ₀ hθ₀ fun η hη => h₀ ▸ hle t η hη
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hD.sub (continuousOn_const (c := d)))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM θ₀ hθ₀)
  -- where the derivative is not near `d`, the family stays below the maximum by a gap
  obtain ⟨γ, hγ, hgap⟩ : ∃ γ > 0, ∀ θ ∈ K, ε / 2 ≤ |D θ - d| →
      G θ t ≤ sSup ((G · t) '' K) - γ := by
    by_cases hF : ∃ θ ∈ K, ε / 2 ≤ |D θ - d|
    · obtain ⟨F, hF₁, hF₂⟩ := (continuousOn_iff_isClosed.mp
        (hD.sub (continuousOn_const (c := d))).abs) (Set.Ici (ε / 2)) isClosed_Ici
      have hC : IsCompact (K ∩ F) := hK.inter_right hF₁
      have hiff : ∀ θ ∈ K, ε / 2 ≤ |D θ - d| → θ ∈ K ∩ F := fun θ hθ h => by
        have : θ ∈ (fun x => |D x - d|) ⁻¹' Set.Ici (ε / 2) ∩ K := ⟨h, hθ⟩
        exact ⟨hθ, (hF₂ ▸ this).1⟩
      obtain ⟨θ₁, h₁, hm⟩ := hC.exists_isMaxOn (hF.elim fun θ h => ⟨θ, hiff θ h.1 h.2⟩)
        ((hG t).mono Set.inter_subset_left)
      refine ⟨sSup ((G · t) '' K) - G θ₁ t, sub_pos.mpr ((hle t θ₁ h₁.1).lt_of_ne fun h => ?_),
        fun θ hθ h => by simpa using hm (hiff θ hθ h)⟩
      -- the gap is positive: a maximizer has the derivative `d`
      have hθ₁ : θ₁ ∈ (fun x => |D x - d|) ⁻¹' Set.Ici (ε / 2) ∩ K := hF₂ ▸ ⟨h₁.2, h₁.1⟩
      have h₂ := hθ₁.1
      rw [Set.mem_preimage, hmax θ₁ h₁.1 fun η hη => h ▸ hle t η hη, sub_self, abs_zero] at h₂
      exact absurd (Set.mem_Ici.mp h₂) (by linarith)
    · exact ⟨1, one_pos, fun θ hθ h => absurd ⟨θ, hθ, h⟩ hF⟩
  -- near `t` the uniform expansion holds and the gap is not closed
  have hnear : ∀ᶠ s in nhds t, |s - t| * (M + ε) < γ := by
    have : ContinuousAt (fun s : ℝ => |s - t| * (M + ε)) t := by fun_prop
    exact this.eventually_lt continuousAt_const (by simpa using hγ)
  filter_upwards [hGD (ε / 2) (by linarith), hnear] with s hs hsγ
  rw [smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
  have hst := abs_nonneg (s - t)
  constructor
  · -- from below by the maximizer at `t`
    have := (abs_le.mp (hs θ₀ hθ₀)).1
    rw [hd₀] at this
    nlinarith [hle s θ₀ hθ₀]
  · -- from above by the maximizer at `s`
    obtain ⟨θ, hθ, h⟩ := hex s
    have h₁ := (abs_le.mp (hs θ hθ)).2
    have h₂ : (D θ - d) * (s - t) ≤ |D θ - d| * |s - t| := abs_mul (D θ - d) _ ▸ le_abs_self _
    rw [h]
    by_cases hc : ε / 2 ≤ |D θ - d|
    · have h₃ := mul_le_mul_of_nonneg_right (hM θ hθ) hst
      change |D θ - d| * |s - t| ≤ M * |s - t| at h₃
      nlinarith [hgap θ hθ hc]
    · have h₃ := mul_le_mul_of_nonneg_right (not_le.mp hc).le hst
      nlinarith [hle t θ hθ]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
