module

public import CORALean.ContSet.Ellipsoid.Float.Operations.PlusHalder
public import CORALean.ContSet.Ellipsoid.Float.Theorems.AbsSubLeBoxRadius
public import CORALean.ContSet.Ellipsoid.Float.Theorems.AddSubMemNominalSet
public import CORALean.ContSet.Ellipsoid.Float.Theorems.NominalDominated
public import CORALean.ContSet.Ellipsoid.Float.Theorems.NominalQEq
public import CORALean.ContSet.Ellipsoid.Float.Theorems.PlusWithinOuter
public import CORALean.ContSet.Ellipsoid.Real.Theorems.PlusScalingsAdmissible
public import CORALean.ContSet.Ellipsoid.Real.Theorems.RepresentsaPointIff
public import CORALean.ContSet.Ellipsoid.Real.Theorems.ToSetEqOfFactor
public import CORALean.ContSet.InflatedContSet.Theorems.PlusSubset
public import CORALean.ContSet.Interval.Float.Theorems.PlusOuter
public import CORALean.ContSet.Interval.Float.Theorems.SubMemResidual

@[expose] public section

/-!
# `Ellipsoid.plusHalder` encloses the Minkowski sum

A point's nominal part is its center, so the sum's is the other set's shifted. In one dimension the
points are within the radii of the centers, and the sum of the radii, rounded up, bounds the sum.
Otherwise the scalings `√(1 + 1/β)`, `√(1 + β)` meet the bound of `plusWithin_outer`
(`plus_scalings_admissible`), and the brackets hold their squares.

## Inputs
* `β` – weight of the enclosure
* `E₁` – first ellipsoid
* `E₂` – second ellipsoid

## Hypotheses
* `hβ` – the weight is positive

## Conclusion
* the Minkowski sum lies in the enclosure
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Pointwise Matrix FloatOps SoundFloatArithmetic InflatedContSet

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A sum with the shape `Q` holds the sum of the sets if `Q`, about the sum of the centers, holds
the sum of the nominal parts. -/
private theorem Ellipsoid.aux_with_outer {Q : Mat 𝕋 n n} {E₁ E₂ : Ellipsoid 𝕋 n}
    (h : ∀ x₁ ∈ nominalSet E₁, ∀ x₂ ∈ nominalSet E₂,
      toRealVec (Ellipsoid.step_halderWith Q E₁ E₂).q
        + ((x₁ + x₂) - (toRealVec E₁.q + toRealVec E₂.q))
        ∈ nominalSet (Ellipsoid.step_halderWith Q E₁ E₂)) : -- --- CONCL ---
    E₁.toSet + E₂.toSet ⊆ (Ellipsoid.step_halderWith Q E₁ E₂).toSet := by -- --- PROOF ---
  refine InflatedContSet.plus_subset (D := (Ellipsoid.centerResidual E₁.q E₂.q).toSet) ?_ ?_
  · rintro _ ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    -- the center's rounding
    have hres : (fun i => toReal (E₁.q i) + toReal (E₂.q i) - toReal (addDown (E₁.q i) (E₂.q i)))
        ∈ (Ellipsoid.centerResidual E₁.q E₂.q).toSet :=
      Interval.sub_mem_residual fun _ => ⟨addDown_le_add _ _, add_le_addUp _ _⟩
    refine ⟨_, h x₁ hx₁ x₂ hx₂, _, hres, ?_⟩
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, toRealVec, Ellipsoid.step_halderWith]
    ring
  · exact subset_trans (Set.add_subset_add_right (Interval.plus_outer _ _))
      (Interval.plus_outer _ _)

omit [SoundFloatArithmetic 𝕋] in
/-- The nominal shapes of two sets with one stored shape agree. -/
private theorem Ellipsoid.aux_shape_eq [SoundFloatArithmetic 𝕋] {E E' : Ellipsoid 𝕋 n}
    (h : E'.Q = E.Q) : (nominal E').ellipsoid.Q = (nominal E).ellipsoid.Q := by
  rw [Ellipsoid.nominal_Q_eq, Ellipsoid.nominal_Q_eq, h]

/-- The nominal part of a point is its center. -/
private theorem Ellipsoid.aux_point {E : Ellipsoid 𝕋 n} (h : E.step_halderIsPoint = true)
    {x : Vec ℝ n} (hx : x ∈ nominalSet E) : -- --- CONCL ---
    x = toRealVec E.q := by -- --- PROOF ---
  simp only [Ellipsoid.step_halderIsPoint, List.all_eq_true, List.mem_finRange, forall_const,
    Bool.and_eq_true] at h
  have hQ0 : toRealMat E.Q = 0 := funext fun i => funext fun j => le_antisymm
    (by simpa [toRealMat, toReal_zero] using toReal_le_of_le (h i j).1)
    (by simpa [toRealMat, toReal_zero] using toReal_le_of_le (h i j).2)
  have hN0 : (nominal E).ellipsoid.Q = 0 := by
    rw [Ellipsoid.nominal_Q_eq, hQ0]
    split_ifs <;> rfl
  have hN : nominalSet E = {toRealVec E.q} := by
    rw [← E.nominal_q]
    exact (Real.Ellipsoid.representsa_point_iff (nominal E).ellipsoid).2 hN0
  rwa [hN] at hx

/-- A point of `E`'s nominal part, moved to another center, for a set with `E`'s shape. -/
private theorem Ellipsoid.aux_shift {E E' : Ellipsoid 𝕋 n} (h : E'.Q = E.Q) {x : Vec ℝ n}
    (hx : x ∈ nominalSet E) :
    toRealVec E'.q + (x - toRealVec E.q) ∈ nominalSet E' := by
  have := Ellipsoid.add_sub_mem_nominalSet (E := E') (F := (nominal E).ellipsoid)
    (by rw [← Ellipsoid.aux_shape_eq h]; exact Ellipsoid.nominal_dominated E') hx
  rwa [E.nominal_q] at this

/-- In one dimension a point within `r` of the center is one of the ellipsoid of shape `r²`. -/
private theorem Ellipsoid.aux_one_dim {E : Ellipsoid 𝕋 1} {r : ℝ} {d : Vec ℝ 1}
    (hd : |d 0| ≤ r) (hQ : r ^ 2 ≤ toReal (E.Q 0 0)) : -- --- CONCL ---
    toRealVec E.q + d ∈ nominalSet E := by -- --- PROOF ---
  have hr : 0 ≤ r := (abs_nonneg _).trans hd
  -- the exact ellipsoid of the factor `r` about the center
  let G : Mat ℝ 1 1 := fun _ _ => r
  let F : Real.Ellipsoid 1 := ⟨G * Gᵀ, toRealVec E.q, by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose G⟩
  have hF : toRealVec E.q + d ∈ F.toSet := by
    rw [F.toSet_eq_of_factor G rfl]
    refine ⟨fun _ => d 0 / r, ?_, ?_⟩
    · -- the quotient is at most one
      have : |d 0 / r| ≤ 1 := by
        rw [abs_div, abs_of_nonneg hr]
        exact div_le_one_of_le₀ hd hr
      rw [norm₂]
      refine Real.sqrt_le_one.mpr ?_
      simpa using this
    · funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, G, F]
      by_cases h0 : r = 0
      · have : d 0 = 0 := by rw [h0] at hd; exact abs_nonpos_iff.mp hd
        simp [h0, this]
      · rw [mul_div_cancel₀ _ h0]
  -- the stored shape dominates it
  have hdom : (toRealMat E.Q - F.Q).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
    · ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      rfl
    · have h1 : F.Q 0 0 = r ^ 2 := by simp [F, G, Matrix.mul_apply, sq]
      simp only [star_trivial, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.sub_apply, h1]
      have h2 : 0 ≤ toRealMat E.Q 0 0 - r ^ 2 := sub_nonneg.mpr hQ
      nlinarith [mul_nonneg h2 (sq_nonneg (v 0))]
  have := Ellipsoid.add_sub_mem_nominalSet (Or.inr hdom) hF
  simpa [F] using this


-- =======================================  MAIN THEOREM  ======================================= --

theorem Ellipsoid.plusHalder_outer {β : 𝕋} (hβ : 0 < toReal β)
    (E₁ E₂ : Ellipsoid 𝕋 n) : -- --- CONCL ---
    E₁.toSet + E₂.toSet ⊆ (Ellipsoid.plusHalder β E₁ E₂).toSet := by -- --- PROOF ---
  unfold Ellipsoid.plusHalder
  split_ifs with h2 h1 hn
  · -- the second is a point
    refine Ellipsoid.aux_with_outer fun x₁ hx₁ x₂ hx₂ => ?_
    have hQ : (Ellipsoid.step_halderWith E₁.Q E₁ E₂).Q = E₁.Q := rfl
    have h := Ellipsoid.aux_shift hQ hx₁
    have he : x₁ + x₂ - (toRealVec E₁.q + toRealVec E₂.q) = x₁ - toRealVec E₁.q := by
      rw [Ellipsoid.aux_point h2 hx₂]
      abel
    rw [he]
    exact h
  · -- the first is a point
    refine Ellipsoid.aux_with_outer fun x₁ hx₁ x₂ hx₂ => ?_
    have hQ : (Ellipsoid.step_halderWith E₂.Q E₁ E₂).Q = E₂.Q := rfl
    have h := Ellipsoid.aux_shift hQ hx₂
    have he : x₁ + x₂ - (toRealVec E₁.q + toRealVec E₂.q) = x₂ - toRealVec E₂.q := by
      rw [Ellipsoid.aux_point h1 hx₁]
      abel
    rw [he]
    exact h
  · -- one dimension
    subst hn
    refine Ellipsoid.aux_with_outer fun x₁ hx₁ x₂ hx₂ => ?_
    set r := addUp (E₁.boxRadius 64 0) (E₂.boxRadius 64 0) with hr
    refine Ellipsoid.aux_one_dim (r := toReal r) ?_ (by rw [sq]; exact mul_le_mulUp r r)
    have a₁ := Ellipsoid.abs_sub_le_boxRadius hx₁ 64 0
    have a₂ := Ellipsoid.abs_sub_le_boxRadius hx₂ 64 0
    have a₃ := add_le_addUp (E₁.boxRadius 64 0) (E₂.boxRadius 64 0)
    have h : ((x₁ + x₂) - (toRealVec E₁.q + toRealVec E₂.q)) 0
        = (x₁ 0 - toReal (E₁.q 0)) + (x₂ 0 - toReal (E₂.q 0)) := by
      simp only [Pi.add_apply, Pi.sub_apply, toRealVec]
      ring
    rw [h]
    exact (abs_add_le _ _).trans (by linarith)
  · -- Halder's scalings
    obtain ⟨hne₁, hne₂, hs⟩ := Real.Ellipsoid.plus_scalings_admissible hβ
    have d₁ := divDown_le_div (one : 𝕋) β hβ
    have d₂ := div_le_divUp (one : 𝕋) β hβ
    rw [toReal_one] at d₁ d₂
    have a₁ := addDown_le_add (one : 𝕋) (divDown one β)
    have a₂ := add_le_addUp (one : 𝕋) (divUp one β)
    have b₁ := addDown_le_add (one : 𝕋) β
    have b₂ := add_le_addUp (one : 𝕋) β
    rw [toReal_one] at a₁ a₂ b₁ b₂
    have hp : 0 < 1 / toReal β := one_div_pos.mpr hβ
    refine Ellipsoid.plusWithin_outer E₁ E₂ ?_ ?_ hne₁ hne₂ hs.le
    · rw [Real.sq_sqrt (by linarith)]
      exact ⟨by linarith, by linarith⟩
    · rw [Real.sq_sqrt (by linarith)]
      exact ⟨b₁, b₂⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
