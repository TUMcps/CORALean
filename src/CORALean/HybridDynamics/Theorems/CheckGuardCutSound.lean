module

public import CORALean.HybridDynamics.Operations.CheckGuardCut
public import CORALean.ContSet.Conversion.Real.Theorems.ZonotopeHPolytopeFacetsExact
public import CORALean.ContSet.Conversion.Real.Theorems.ZonotopeMemHPolytopeFacetsIff
public import CORALean.ContSet.Zonotope.Float.Theorems.MemToSetIffContainsAt
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.LinearAlgebra.StdBasis

@[expose] public section

/-!
# An accepted enclosure holds every point of the sets on the hyperplane, up to the tolerance

## Inputs
* `tol` – tolerance
* `a` – normal of the hyperplane
* `d` – its offset
* `c` – center of the claimed enclosure
* `G` – its generators
* `Zs` – sets whose cut it has to hold

## Hypotheses
* `h` – the check accepts

## Conclusion
* every point `x` of a set of `Zs` with `a x = d` is within `tol` of a point `c + G β` with
  `|β| ≤ 1` in every coordinate
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic ContSet ContSetLike Matrix

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {m p : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A linear function over the set is at most its support. -/
private theorem HybridAutomaton.aux_le_supportRat {Z : Zonotope (Vec 𝕋 (m + 1))}
    {v : Fin (m + 1) → ℚ} {x : Vec ℝ (m + 1)} (hx : x ∈ Z.toSet) : -- --- CONCL ---
    ∑ j, (v j : ℝ) * x j
      ≤ ((HybridAutomaton.step_supportRat Z v : ℚ) : ℝ) := by -- --- PROOF ---
  -- the point: center, generators with their factors, error
  obtain ⟨β, hβ, e, he, hxj⟩ := Zonotope.mem_toSet_iff_containsAt.mp hx
  simp only [HybridAutomaton.step_supportRat, Rat.cast_add, Rat.cast_mul, Rat.cast_sum,
    Rat.cast_abs, Rat.cast_max, ToRat.toReal_toRat]
  -- the value: center, generators, error
  have hsplit : ∑ j, (v j : ℝ) * x j
      = ∑ j, (v j : ℝ) * toReal (Z.c j) + ∑ g, (∑ j, (v j : ℝ) * toReal (Z.G g j)) * β g
        + ∑ j, (v j : ℝ) * e j := by
    have hsum : ∑ g, (∑ j, (v j : ℝ) * toReal (Z.G g j)) * β g
        = ∑ j, (v j : ℝ) * ∑ g, toReal (Z.G g j) * β g := by
      simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [hsum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [hxj j]; ring
  -- the generators and the error box are bounded by their terms in the support
  have hgen : ∑ g, (∑ j, (v j : ℝ) * toReal (Z.G g j)) * β g
      ≤ ∑ g, |∑ j, (v j : ℝ) * toReal (Z.G g j)| := by
    refine Finset.sum_le_sum fun g _ => (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hβ g)
  have herr : ∑ j, (v j : ℝ) * e j
      ≤ ∑ j, max ((v j : ℝ) * toReal (Z.I_error.inf j)) ((v j : ℝ) * toReal (Z.I_error.sup j)) := by
    refine Finset.sum_le_sum fun j _ => ?_
    rcases le_total 0 (v j : ℝ) with hv | hv
    · exact le_max_of_le_right (mul_le_mul_of_nonneg_left (he j).2 hv)
    · exact le_max_of_le_left (mul_le_mul_of_nonpos_left (he j).1 hv)
  linarith

/-- A bound of the cut holds at every point of the set on the hyperplane. -/
private theorem HybridAutomaton.aux_cutBelow_sound {Z : Zonotope (Vec 𝕋 (m + 1))}
    {a v : Fin (m + 1) → ℚ} {d b : ℚ} (h : HybridAutomaton.step_cutBelow a d v b Z = true)
    {x : Vec ℝ (m + 1)} (hx : x ∈ Z.toSet) (ha : ∑ j, (a j : ℝ) * x j = d) : -- --- CONCL ---
    ∑ j, (v j : ℝ) * x j ≤ b := by -- --- PROOF ---
  obtain ⟨t, -, ht⟩ := List.any_eq_true.mp h
  have ht := (Rat.cast_le (K := ℝ)).mpr (of_decide_eq_true ht)
  rw [Rat.cast_add, Rat.cast_mul] at ht
  have hs := HybridAutomaton.aux_le_supportRat (v := fun j => v j - t * a j) hx
  have hsplit : ∑ j, ((v j - t * a j : ℚ) : ℝ) * x j
      = ∑ j, (v j : ℝ) * x j - (t : ℝ) * d := by
    rw [← ha, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  linarith

/-- A set on one side of the hyperplane has no point on it. -/
private theorem HybridAutomaton.aux_missesPlane_sound {Z : Zonotope (Vec 𝕋 (m + 1))}
    {a : Fin (m + 1) → ℚ} {d : ℚ} {x : Vec ℝ (m + 1)} (hx : x ∈ Z.toSet)
    (ha : ∑ j, (a j : ℝ) * x j = d) : -- --- CONCL ---
    HybridAutomaton.step_missesPlane a d Z = false := by -- --- PROOF ---
  refine decide_eq_false (not_or.mpr ⟨fun h => ?_, fun h => ?_⟩)
  · have h := (Rat.cast_lt (K := ℝ)).mpr h
    have hs := HybridAutomaton.aux_le_supportRat (v := a) hx
    linarith
  · have h := (Rat.cast_lt (K := ℝ)).mpr h
    have hs := HybridAutomaton.aux_le_supportRat (v := fun j => -a j) hx
    simp only [Rat.cast_neg, neg_mul, Finset.sum_neg_distrib] at hs h
    linarith


/-- A normal is zero or a multiple of its direction. -/
private theorem HybridAutomaton.aux_direction (v : Fin (m + 1) → ℚ) : -- --- CONCL ---
    ∃ t : ℚ, ∀ j, v j = t * (HybridAutomaton.step_direction v)[j] := by -- --- PROOF ---
  unfold HybridAutomaton.step_direction
  cases h : (List.finRange (m + 1)).find? fun i => v i ≠ 0 with
  | none =>
    refine ⟨0, fun j => ?_⟩
    have := List.find?_eq_none.mp h j (List.mem_finRange j)
    rw [zero_mul]
    simpa using this
  | some i =>
    have hi : v i ≠ 0 := by simpa using List.find?_some h
    refine ⟨v i, fun j => ?_⟩
    rw [Fin.getElem_fin, Vector.getElem_ofFn]
    exact (mul_div_cancel₀ _ hi).symm


/-- On a direction with two accepted bounds, the point lies in the slab of the zonotope. -/
private theorem HybridAutomaton.aux_slab {Z : Zonotope (Vec 𝕋 (m + 1))}
    {a w c : Fin (m + 1) → ℚ} {d : ℚ} {W : Fin p → Fin (m + 1) → ℚ}
    (h1 : HybridAutomaton.step_cutBelow a d w (∑ i, w i * c i + ∑ k, |∑ i, w i * W k i|) Z = true)
    (h2 : HybridAutomaton.step_cutBelow a d (fun i => -w i)
      (-∑ i, w i * c i + ∑ k, |∑ i, w i * W k i|) Z = true)
    {x : Vec ℝ (m + 1)} (hx : x ∈ Z.toSet) (ha : ∑ j, (a j : ℝ) * x j = d) : -- --- CONCL ---
    |(fun i => (w i : ℝ)) ⬝ᵥ (x - fun i => (c i : ℝ))|
      ≤ ∑ k, |(fun i => (w i : ℝ)) ⬝ᵥ fun i => (W k i : ℝ)| := by -- --- PROOF ---
  have h1 := HybridAutomaton.aux_cutBelow_sound h1 hx ha
  have h2 := HybridAutomaton.aux_cutBelow_sound h2 hx ha
  simp only [Rat.cast_add, Rat.cast_neg, Rat.cast_sum, Rat.cast_mul, Rat.cast_abs, neg_mul,
    Finset.sum_neg_distrib] at h1 h2
  rw [dotProduct_sub, abs_le]
  simp only [dotProduct]
  constructor <;> linarith


-- =======================================  MAIN THEOREM  ======================================= --

theorem HybridAutomaton.checkGuardCut_sound {tol : ℚ} {a : Fin (m + 1) → ℚ} {d : ℚ}
    {c : Fin (m + 1) → ℚ} {G : Fin p → Fin (m + 1) → ℚ}
    {Zs : List (Zonotope (Vec 𝕋 (m + 1)))}
    (h : HybridAutomaton.checkGuardCut tol a d c G Zs = true) : -- --- CONCL ---
    ∀ Z ∈ Zs, ∀ x ∈ Z.toSet, ∑ j, (a j : ℝ) * x j = d →
      ∃ β : Fin p → ℝ, (∀ k, |β k| ≤ 1) ∧
        ∀ i, |x i - ((c i : ℝ) + ∑ k, (G k i : ℝ) * β k)| ≤ tol := by -- --- PROOF ---
  intro Z hZ x hx ha
  simp only [HybridAutomaton.checkGuardCut, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨htol, hfac⟩ := h
  have htolR : (0 : ℝ) < tol := by exact_mod_cast htol
  have hcut : Z ∈ Zs.filter fun Z => !HybridAutomaton.step_missesPlane a d Z :=
    List.mem_filter.mpr ⟨hZ, by rw [HybridAutomaton.aux_missesPlane_sound hx ha]; rfl⟩
  -- the claimed zonotope with the box of radius `tol`, over ℝ
  set W := HybridAutomaton.step_inflate tol G with hW
  let Y : Real.Zonotope (Vec ℝ (m + 1)) :=
    ⟨p + (m + 1), fun i => (c i : ℝ), fun k i => (W k i : ℝ)⟩
  have hbox : ∀ i : Fin (m + 1), Y.G (Fin.natAdd p i) = (tol : ℝ) • Pi.single i 1 := by
    intro i
    funext j
    show ((W (Fin.natAdd p i) j : ℚ) : ℝ) = _
    rw [hW, HybridAutomaton.step_inflate, Fin.append_right]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  -- the box makes it full-dimensional
  have hspan : Submodule.span ℝ (Set.range Y.G) = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun ℝ (Fin (m + 1))).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have h1 : (tol : ℝ)⁻¹ • Y.G (Fin.natAdd p i) = Pi.basisFun ℝ (Fin (m + 1)) i := by
      rw [hbox i, smul_smul, inv_mul_cancel₀ htolR.ne', one_smul, Pi.basisFun_apply]
    rw [← h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have hG : ¬∀ j, Y.G j = 0 := by
    intro h0
    have h1 := congrFun (h0 (Fin.natAdd p 0)) 0
    rw [hbox 0] at h1
    simp [htolR.ne'] at h1
  -- the point lies in it, facet by facet
  have hxY : x ∈ Y.toSet := by
    rw [← Real.Zonotope.hPolytopeFacets_exact _ hspan, Real.Zonotope.mem_hPolytopeFacets_iff _ hG]
    intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    obtain ⟨⟨l, hl⟩, -, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hu).1
    have hlen := (List.mem_sublistsLen.mp hl).2
    -- the normal of the row is the rational one that the check used
    have hu' : ∀ i, ((HybridAutomaton.step_cutNormal W l hlen i : ℚ) : ℝ)
        = Y.facetNormal (fun j => l.get ⟨j, by omega⟩) i := by
      intro i
      rw [HybridAutomaton.step_cutNormal, detLaplace_eq, Real.Zonotope.facetNormal, nCross,
        Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one]
      congr 1
      rw [← Rat.coe_castHom, RingHom.map_det]
      congr 1
    -- its direction is one that the check tried
    have hmem : HybridAutomaton.step_direction (HybridAutomaton.step_cutNormal W l hlen)
        ∈ ((List.sublistsLen m (List.finRange (p + (m + 1)))).map fun l =>
          if h : l.length = m then
            HybridAutomaton.step_direction (HybridAutomaton.step_cutNormal W l h)
          else Vector.replicate (m + 1) 0).dedup :=
      List.mem_dedup.mpr (List.mem_map.mpr ⟨l, hl, by rw [dif_pos hlen]⟩)
    have hchk := List.all_eq_true.mp hfac _ hmem
    have hchk := List.all_eq_true.mp hchk Z hcut
    rw [Bool.and_eq_true] at hchk
    -- the normal is a multiple of the direction
    obtain ⟨t, ht⟩ := HybridAutomaton.aux_direction (HybridAutomaton.step_cutNormal W l hlen)
    obtain ⟨w, hw⟩ : ∃ w : Fin (m + 1) → ℚ, w = fun i =>
        (HybridAutomaton.step_direction (HybridAutomaton.step_cutNormal W l hlen))[i] := ⟨_, rfl⟩
    have hmain := HybridAutomaton.aux_slab (w := w) (c := c) (W := W)
      (by rw [hw]; exact hchk.1) (by rw [hw]; exact hchk.2) hx ha
    have hscale : Y.facetNormal (fun j => l.get ⟨j, by omega⟩)
        = (t : ℝ) • fun i => (w i : ℝ) := by
      funext i
      rw [← hu', ht i, Rat.cast_mul, hw]
      rfl
    have hu : |Y.facetNormal (fun j => l.get ⟨j, by omega⟩) ⬝ᵥ (x - Y.c)|
        ≤ ∑ k, |Y.facetNormal (fun j => l.get ⟨j, by omega⟩) ⬝ᵥ Y.G k| := by
      rw [hscale]
      simp only [smul_dotProduct, smul_eq_mul, abs_mul, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hmain (abs_nonneg _)
    -- the normal scaled as in the row
    simp only [smul_dotProduct, smul_eq_mul, abs_mul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)
  obtain ⟨γ, hγ, hxγ⟩ := hxY
  -- the factors of the generators of the enclosure, the others stay within `tol`
  refine ⟨fun k => γ (Fin.castAdd (m + 1) k), fun k => hγ _, fun i => ?_⟩
  have hxi : x i = (c i : ℝ) + ∑ k : Fin (p + (m + 1)), γ k * (W k i : ℝ) := by
    have := congrFun hxγ i
    simpa only [Y, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
  -- the box generators beside coordinate `i` vanish there
  have hsum : ∑ k : Fin (p + (m + 1)), γ k * (W k i : ℝ)
      = ∑ k, (G k i : ℝ) * γ (Fin.castAdd (m + 1) k) + γ (Fin.natAdd p i) * tol := by
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [hW, HybridAutomaton.step_inflate, Fin.append_left, mul_comm]
    · rw [Finset.sum_eq_single i]
      · rw [hW, HybridAutomaton.step_inflate, Fin.append_right, if_pos rfl]
      · intro j _ hj
        rw [hW, HybridAutomaton.step_inflate, Fin.append_right, if_neg hj, Rat.cast_zero, mul_zero]
      · exact fun h => absurd (Finset.mem_univ i) h
  -- what is left is the factor of the box generator of `i`
  have hdiff : x i - ((c i : ℝ) + ∑ k, (G k i : ℝ) * γ (Fin.castAdd (m + 1) k))
      = γ (Fin.natAdd p i) * tol := by
    rw [hxi, hsum]; ring
  rw [hdiff, abs_mul, abs_of_pos htolR]
  exact mul_le_of_le_one_left htolR.le (hγ _)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
