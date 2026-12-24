module

public import CORALean.ContSet.Zonotope.Float.Operations.ContainsZonotopeFacets
public import CORALean.ContSet.Zonotope.Float.Theorems.ContainsZonotopeFullDimSound
public import CORALean.ContSet.Zonotope.Float.Theorems.MemNominalSet

@[expose] public section

/-!
# A `true` from `Zonotope.containsZonotopeFacets` proves containment

At the pivots the facet test gives factors of the outer set for a point of the inner one
(`Zonotope.containsZonotopeFullDim_sound`). The checked equations determine every other coordinate
from the pivots, for the point as for the outer generators, so the same factors give the point. The
elimination needs no proof: the equations are checked for the basis it returns.

## Inputs
* `Z₂` – outer zonotope
* `Z₁` – inner zonotope

## Hypotheses
* `h` – test returns true

## Conclusion
* inner zonotope is contained in the outer
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps Pointwise SoundFloatArithmetic InflatedContSet

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

omit [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] in
/-- The equations of the span over ℝ. -/
private theorem aux_inSpan {B : List (Fin n × Vector ℚ n)} {x : Fin n → ℚ}
    (h : Zonotope.step_inSpan B x = true) (i : Fin n) :
    (x i : ℝ) = ∑ j : Fin B.length, (x (B.get j).1 : ℝ) * ((B.get j).2[i] : ℚ) := by
  have := of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange i))
  exact_mod_cast this

omit [ToRat 𝕋] in
/-- Without an error box a zonotope is its nominal set. -/
private theorem aux_atPivots (Z : Zonotope (Vec 𝕋 n)) {r : ℕ} (p : Fin r → Fin n)
    (x : Vec ℝ r) : -- --- CONCL ---
    x ∈ (Z.step_atPivots p).toSet ↔ x ∈ nominalSet (Z.step_atPivots p) := by -- --- PROOF ---
  have h0 : ∀ e : Vec ℝ r, e ∈ (Z.step_atPivots p).I_error.toSet ↔ e = 0 := fun e => by
    constructor
    · intro he
      funext i
      have h := he i
      have h1 : toReal ((Interval.origin r : Interval (Vec 𝕋 r)).inf i) ≤ e i := h.1
      have h2 : e i ≤ toReal ((Interval.origin r : Interval (Vec 𝕋 r)).sup i) := h.2
      simp only [Interval.origin, toReal_zero] at h1 h2
      exact le_antisymm h2 h1
    · rintro rfl i
      show toReal (zero : 𝕋) ≤ 0 ∧ (0 : ℝ) ≤ toReal (zero : 𝕋)
      simp [toReal_zero]
  constructor
  · intro hx
    obtain ⟨y, hy, e, he, rfl⟩ := Set.mem_add.mp hx
    rw [(h0 e).mp he, add_zero]
    exact hy
  · exact fun hx => Set.mem_add.mpr ⟨x, hx, 0, (h0 0).mpr rfl, add_zero x⟩


-- =======================================  MAIN THEOREM  ======================================= --

theorem Zonotope.containsZonotopeFacets_sound {Z₂ Z₁ : Zonotope (Vec 𝕋 n)}
    (h : Z₂.containsZonotopeFacets Z₁ = true) : -- --- CONCL ---
    Z₁.toSet ⊆ Z₂.toSet := by -- --- PROOF ---
  simp only [Zonotope.containsZonotopeFacets, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    forall_const, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h2, hc⟩, h1⟩, hF⟩, hE⟩ := h
  generalize Z₂.step_spanBasis = B at h2 hc h1 hF
  -- the error boxes nest
  have hE' : ∀ i, toReal (Z₂.I_error.inf i) ≤ toReal (Z₁.I_error.inf i)
      ∧ toReal (Z₁.I_error.sup i) ≤ toReal (Z₂.I_error.sup i) := by
    intro i
    simp only [← ToRat.toReal_toRat]
    exact_mod_cast hE i
  intro x hx
  obtain ⟨y, hy, e, he, rfl⟩ := Set.mem_add.mp hx
  obtain ⟨α, hα, hy'⟩ := Zonotope.mem_nominalSet_iff.mp hy
  -- factors of the outer set that meet the point at the pivots
  have hγ : ∃ γ : Vec ℝ Z₂.h, (∀ k, |γ k| ≤ 1) ∧ ∀ j : Fin B.length,
      y (B.get j).1 = toReal (Z₂.c (B.get j).1) + ∑ k, toReal (Z₂.G k (B.get j).1) * γ k := by
    unfold Zonotope.step_facetsAtPivots at hF
    split at hF
    · next h0 => exact ⟨0, by simp, fun j => absurd j.isLt (by omega)⟩
    · next m hm =>
      have hin : (fun j => y (B.get (j.cast hm.symm)).1) ∈
          (Z₁.step_atPivots fun j : Fin (m + 1) => (B.get (j.cast hm.symm)).1).toSet :=
        (aux_atPivots _ _ _).mpr (Zonotope.mem_nominalSet_iff.mpr ⟨α, hα, fun j => hy' _⟩)
      obtain ⟨γ, hγ1, hγ2⟩ := Zonotope.mem_nominalSet_iff.mp
        ((aux_atPivots _ _ _).mp (Zonotope.containsZonotopeFullDim_sound hF hin))
      exact ⟨γ, hγ1, fun j => hγ2 (j.cast hm)⟩
  obtain ⟨γ, hγ1, hγ2⟩ := hγ
  refine Set.mem_add.mpr ⟨y, Zonotope.mem_nominalSet_iff.mpr ⟨γ, hγ1, fun i => ?_⟩, e, fun i =>
    ⟨le_trans (hE' i).1 (he i).1, le_trans (he i).2 (hE' i).2⟩, rfl⟩
  -- a point of the span is given by its entries at the pivots
  have hc' := aux_inSpan hc
  have h1' := fun k => aux_inSpan (h1 k)
  have h2' := fun k => aux_inSpan (h2 k)
  push_cast at hc'
  simp only [ToRat.toReal_toRat] at hc' h1' h2'
  have key : y i - toReal (Z₂.c i) = ∑ k, toReal (Z₂.G k i) * γ k := by
    calc y i - toReal (Z₂.c i)
        -- the point: the center shift and the inner generators
        = (toReal (Z₁.c i) - toReal (Z₂.c i)) + ∑ k, toReal (Z₁.G k i) * α k := by
          rw [hy' i]; ring
      _ = ∑ j : Fin B.length, (y (B.get j).1 - toReal (Z₂.c (B.get j).1))
            * ((B.get j).2[i] : ℚ) := by
          rw [hc' i]
          simp only [h1' _ i, Finset.sum_mul]
          rw [Finset.sum_comm, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hy' (B.get j).1, add_sub_right_comm, add_mul, Finset.sum_mul]
          congr 1
          exact Finset.sum_congr rfl fun k _ => by ring
      -- the same entries at the pivots as the outer generators with their factors
      _ = ∑ k, toReal (Z₂.G k i) * γ k := by
          simp only [h2' _ i, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hγ2 j, add_sub_cancel_left, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by ring
  linarith

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
