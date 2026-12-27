module

public import CORALean.ContSet.Interval.Float.Theorems.LinCombOuter
public import CORALean.ContSet.Interval.Float.Theorems.MemPoint
public import CORALean.ContSet.Interval.Float.Theorems.OriginExact
public import CORALean.ContSet.Interval.Float.Theorems.PlusOuter
public import CORALean.ContSet.PolyZonotope.Float.Definitions.Fiber
public import CORALean.ContSet.PolyZonotope.Float.Operations.EncloseShared
public import CORALean.ContSet.PolyZonotope.Float.Theorems.MemGeneratorErrorMonomial
public import CORALean.ContSet.PolyZonotope.Real.Theorems.AbsMonomialLeOne
public import CORALean.ContSet.Zonotope.Float.Theorems.EncloseCutOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.MemNominalSet
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `encloseShared` at one value of the shared factors

At the value `σ` of the new factor the dependent generators give the point
`½(c₁+c₂) + σ ½(c₁-c₂) + Σ (½(gᵢ₁+gᵢ₂) + σ ½(gᵢ₁-gᵢ₂)) mᵢ`, which at `σ = 2 lam - 1` combines the
two sets' dependent parts by `lam`; the stored generators differ from these by the gaps, and the new
factor and the monomials are at most one. The independent parts pair as in `Zonotope.encloseCut`.

## Inputs
* `A` – first polynomial zonotope
* `B` – second polynomial zonotope
* `a` – value of the shared factors
* `x` – point of the first set at that value
* `y` – point of the second set at that value
* `lam` – weight of the first point

## Hypotheses
* `hp` – both have the same number of factors
* `hh` – both have the same number of dependent generators
* `hE` – both have the same exponent matrix
* `ha` – the factors lie in the unit box
* `hx` – the first point is one of `A` at `a`
* `hy` – the second point is one of `B` at `a`
* `hlam` – the weight lies in `[0, 1]`

## Conclusion
* the combined point lies in the enclosure at `a` and the new factor's value
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Pointwise FloatOps SoundFloatArithmetic InflatedContSet

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The monomials of the enclosure's exponents at the factors `a` and the new one `σ`. -/
private theorem PolyZonotope.aux_monomial_enclose {p h : ℕ} (E : Fin p → Fin h → ℕ)
    (a : Fin p → ℝ) (σ : ℝ) : -- --- CONCL ---
    (∀ l, Real.PolyZonotope.monomial (PolyZonotope.step_encloseE E) (Fin.snoc a σ)
        (Fin.castAdd 1 (Fin.castAdd h l)) = Real.PolyZonotope.monomial E a l)
    ∧ (∀ l, Real.PolyZonotope.monomial (PolyZonotope.step_encloseE E) (Fin.snoc a σ)
        (Fin.castAdd 1 (Fin.natAdd h l)) = Real.PolyZonotope.monomial E a l * σ)
    ∧ Real.PolyZonotope.monomial (PolyZonotope.step_encloseE E) (Fin.snoc a σ)
        (Fin.natAdd (h + h) (0 : Fin 1)) = σ := by -- --- PROOF ---
  refine ⟨fun l => ?_, fun l => ?_, ?_⟩
  all_goals
    simp only [Real.PolyZonotope.monomial, PolyZonotope.step_encloseE, Fin.prod_univ_castSucc,
      Fin.snoc_castSucc, Fin.snoc_last, Fin.lastCases_castSucc, Fin.lastCases_last,
      Fin.append_left, Fin.append_right, pow_zero, mul_one, one_mul, pow_one, Finset.prod_const_one]


/-- A halved sum and its rounding down: the stored value is below the exact one by at most the gap
of the two directed halvings. -/
private theorem PolyZonotope.aux_half_sum (x y : 𝕋) : -- --- CONCL ---
    0 ≤ (toReal x + toReal y) / 2 - toReal (half (addDown x y))
    ∧ (toReal x + toReal y) / 2 - toReal (half (addDown x y))
      ≤ toReal (subUp (half (addUp x y)) (half (addDown x y))) := by -- --- PROOF ---
  have h1 := addDown_le_add x y
  have h2 := add_le_addUp x y
  have h3 := sub_le_subUp (half (addUp x y)) (half (addDown x y))
  simp only [toReal_half] at h3 ⊢
  constructor <;> linarith

/-- The same for a halved difference. -/
private theorem PolyZonotope.aux_half_diff (x y : 𝕋) : -- --- CONCL ---
    0 ≤ (toReal x - toReal y) / 2 - toReal (half (subDown x y))
    ∧ (toReal x - toReal y) / 2 - toReal (half (subDown x y))
      ≤ toReal (subUp (half (subUp x y)) (half (subDown x y))) := by -- --- PROOF ---
  have h1 := subDown_le_sub x y
  have h2 := sub_le_subUp x y
  have h3 := sub_le_subUp (half (subUp x y)) (half (subDown x y))
  simp only [toReal_half] at h3 ⊢
  constructor <;> linarith

/-- The point of the stored enclosure at the new factor `σ`, against the exact one: they differ by
a point of the center's residual and of the generators' error box. -/
private theorem PolyZonotope.aux_core {p h : ℕ} (c₁ c₂ : Vec 𝕋 n) (g₁ g₂ : Fin h → Vec 𝕋 n)
    (E : Fin p → Fin h → ℕ) (a : Fin p → ℝ) (ha : ∀ k, |a k| ≤ 1) (σ : ℝ)
    (hσ : |σ| ≤ 1) : -- --- CONCL ---
    ∃ d ∈ (PolyZonotope.midpointResidual c₁ c₂).toSet,
      ∃ f ∈ (PolyZonotope.generatorError
          fun i l => PolyZonotope.step_encloseGap c₁ c₂ g₁ g₂ l i).toSet, ∀ i,
      (toReal (c₁ i) + toReal (c₂ i)) / 2 + σ * ((toReal (c₁ i) - toReal (c₂ i)) / 2)
        + ∑ l, ((toReal (g₁ l i) + toReal (g₂ l i)) / 2
            + σ * ((toReal (g₁ l i) - toReal (g₂ l i)) / 2)) * Real.PolyZonotope.monomial E a l
      = toReal (PolyZonotope.midpoint c₁ c₂ i)
        + ∑ l, toReal (PolyZonotope.step_encloseGen c₁ c₂ g₁ g₂ l i)
            * Real.PolyZonotope.monomial (PolyZonotope.step_encloseE E) (Fin.snoc a σ) l
        + d i + f i := by -- --- PROOF ---
  obtain ⟨hm1, hm2, hm3⟩ := PolyZonotope.aux_monomial_enclose E a σ
  have hmono : ∀ l, |Real.PolyZonotope.monomial E a l| ≤ 1 := fun l =>
    Real.PolyZonotope.abs_monomial_le_one E ha l
  -- the exact and the stored value of each generator, and the coefficient it carries
  let Δ : Mat ℝ n (h + h + 1) := fun i => Fin.append (Fin.append
    (fun l => (toReal (g₁ l i) + toReal (g₂ l i)) / 2
      - toReal (PolyZonotope.midpoint (g₁ l) (g₂ l) i))
    (fun l => (toReal (g₁ l i) - toReal (g₂ l i)) / 2
      - toReal (PolyZonotope.halfDiff (g₁ l) (g₂ l) i)))
    (fun _ => (toReal (c₁ i) - toReal (c₂ i)) / 2 - toReal (PolyZonotope.halfDiff c₁ c₂ i))
  let t : Vec ℝ (h + h + 1) := Fin.append (Fin.append (fun l => Real.PolyZonotope.monomial E a l)
    (fun l => σ * Real.PolyZonotope.monomial E a l)) (fun _ => σ)
  -- each generator's gap is bounded by the gap of its rounded sum or difference
  have hG : ∀ i l, |Δ i l| ≤ toReal (PolyZonotope.step_encloseGap c₁ c₂ g₁ g₂ l i) := by
    intro i l
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · refine Fin.addCases (fun l => ?_) (fun l => ?_) l
      · simp only [Δ, PolyZonotope.step_encloseGap, Fin.append_left, PolyZonotope.midpoint,
          PolyZonotope.halfDiff]
        obtain ⟨h0, h1⟩ := PolyZonotope.aux_half_sum (g₁ l i) (g₂ l i)
        rw [abs_of_nonneg h0]
        exact h1
      · simp only [Δ, PolyZonotope.step_encloseGap, Fin.append_left, Fin.append_right,
          PolyZonotope.midpoint, PolyZonotope.halfDiff]
        obtain ⟨h0, h1⟩ := PolyZonotope.aux_half_diff (g₁ l i) (g₂ l i)
        rw [abs_of_nonneg h0]
        exact h1
    · simp only [Δ, PolyZonotope.step_encloseGap, Fin.append_right, PolyZonotope.midpoint,
        PolyZonotope.halfDiff]
      obtain ⟨h0, h1⟩ := PolyZonotope.aux_half_diff (c₁ i) (c₂ i)
      rw [abs_of_nonneg h0]
      exact h1
  -- the coefficients of the generators are at most one
  have ht : ∀ l, |t l| ≤ 1 := by
    intro l
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · refine Fin.addCases (fun l => ?_) (fun l => ?_) l
      · simpa only [t, Fin.append_left] using hmono l
      · simp only [t, Fin.append_left, Fin.append_right]
        rw [abs_mul]
        exact mul_le_one₀ hσ (abs_nonneg _) (hmono l)
    · simpa only [t, Fin.append_right] using hσ
  refine ⟨fun i => (toReal (c₁ i) + toReal (c₂ i)) / 2 - toReal (PolyZonotope.midpoint c₁ c₂ i),
    Interval.sub_mem_residual (fun i => ⟨?_, ?_⟩), _, PolyZonotope.mem_generatorError hG ht,
    fun i => ?_⟩
  · simp only [toReal_half]
    linarith [addDown_le_add (c₁ i) (c₂ i)]
  · simp only [toReal_half]
    linarith [add_le_addUp (c₁ i) (c₂ i)]
  · -- the sums over the three blocks
    simp only [Fin.sum_univ_add, Δ, t, Fin.append_left, Fin.append_right, hm1, hm2,
      PolyZonotope.step_encloseGen]
    have hm3' : Real.PolyZonotope.monomial (PolyZonotope.step_encloseE E) (Fin.snoc a σ)
        (Fin.natAdd (h + h) (default : Fin 1)) = σ := hm3
    simp only [Finset.univ_unique, Finset.sum_singleton, hm3']
    -- the four sums at each generator are the exact value's, termwise
    have hsum : ∑ l : Fin h, ((toReal (g₁ l i) + toReal (g₂ l i)) / 2
        + σ * ((toReal (g₁ l i) - toReal (g₂ l i)) / 2)) * Real.PolyZonotope.monomial E a l
      = ∑ l : Fin h, (toReal (PolyZonotope.midpoint (g₁ l) (g₂ l) i)
            * Real.PolyZonotope.monomial E a l
          + toReal (PolyZonotope.halfDiff (g₁ l) (g₂ l) i)
            * (Real.PolyZonotope.monomial E a l * σ)
          + (((toReal (g₁ l i) + toReal (g₂ l i)) / 2
              - toReal (PolyZonotope.midpoint (g₁ l) (g₂ l) i))
              * Real.PolyZonotope.monomial E a l
            + ((toReal (g₁ l i) - toReal (g₂ l i)) / 2
              - toReal (PolyZonotope.halfDiff (g₁ l) (g₂ l) i))
              * (σ * Real.PolyZonotope.monomial E a l))) :=
      Finset.sum_congr rfl fun l _ => by ring
    rw [hsum]
    simp only [Finset.sum_add_distrib]
    ring


/-- The origin is a point of the zonotope about it with the generators `GI`, and so is every
combination of them. -/
private theorem PolyZonotope.aux_ind_mem {q : ℕ} (GI : Fin q → Vec 𝕋 n) {β : Fin q → ℝ}
    (hβ : ∀ j, |β j| ≤ 1) : -- --- CONCL ---
    (fun i => ∑ j, toReal (GI j i) * β j)
      ∈ (⟨q, fun _ => zero, GI, Interval.origin n⟩ :
        Zonotope (Vec 𝕋 n)).toSet := by -- --- PROOF ---
  have h0 : (0 : Vec ℝ n) ∈ (Interval.origin n : Interval (Vec 𝕋 n)).toSet := by
    rw [Interval.origin_exact]
    exact Set.mem_singleton _
  have hz : (fun i => ∑ j, toReal (GI j i) * β j) + 0
      ∈ InflatedContSet.nominalSet (⟨q, fun _ => zero, GI, Interval.origin n⟩ :
          Zonotope (Vec 𝕋 n)) + (Interval.origin n : Interval (Vec 𝕋 n)).toSet :=
    Set.add_mem_add (Zonotope.mem_nominalSet_iff.mpr ⟨β, hβ, fun i => by
      simp [toReal_zero]⟩) h0
  rw [add_zero] at hz
  exact hz

/-- The assembly: the exact dependent part at `σ`, an independent point of the enclosure, and an
error point of the hull of the two boxes land in the stored enclosure at the factors `a`, `σ`. -/
private theorem PolyZonotope.aux_assemble (A B : PolyZonotope (Vec 𝕋 n)) (hh : B.h = A.h)
    {a : Fin A.p → ℝ} (ha : ∀ k, |a k| ≤ 1) {σ : ℝ} (hσ : |σ| ≤ 1) {zi e z0 : Vec ℝ n}
    (hzi : zi ∈ (Zonotope.encloseCut (⟨A.q, fun _ => zero, A.GI, Interval.origin n⟩ :
        Zonotope (Vec 𝕋 n)) ⟨B.q, fun _ => zero, B.GI, Interval.origin n⟩).toSet)
    (he : e ∈ (A.I_error.linComb B.I_error).toSet)
    (hz0 : ∀ i, z0 i = (toReal (A.c i) + toReal (B.c i)) / 2
        + σ * ((toReal (A.c i) - toReal (B.c i)) / 2)
        + ∑ l, ((toReal (A.G l i) + toReal (B.G (Fin.cast hh.symm l) i)) / 2
            + σ * ((toReal (A.G l i) - toReal (B.G (Fin.cast hh.symm l) i)) / 2))
          * Real.PolyZonotope.monomial A.E a l) : -- --- CONCL ---
    z0 + zi + e ∈ (A.encloseShared B hh).fiber (Fin.snoc a σ) := by -- --- PROOF ---
  obtain ⟨d, hd, f, hf, heq⟩ := PolyZonotope.aux_core A.c B.c A.G
    (fun l => B.G (Fin.cast hh.symm l)) A.E a ha σ hσ
  obtain ⟨nZ, hnZ, eZ, heZ, rfl⟩ := hzi
  obtain ⟨β', hβ', hnZeq⟩ := Zonotope.mem_nominalSet_iff.mp hnZ
  -- the enclosure of the two independent parts, as the definition forms it
  let Z : Zonotope (Vec 𝕋 n) := Zonotope.encloseCut
    ⟨A.q, fun _ => zero, A.GI, Interval.origin n⟩ ⟨B.q, fun _ => zero, B.GI, Interval.origin n⟩
  -- the dependent point, the independent point and the error point
  refine ⟨β', hβ',
    (e + d) + (f + (eZ + fun i => toReal (Z.c i))),
    Interval.plus_outer _ _ (Set.add_mem_add (Interval.plus_outer _ _ (Set.add_mem_add he hd))
      (Interval.plus_outer _ _ (Set.add_mem_add hf (Interval.plus_outer _ _
        (Set.add_mem_add heZ (Interval.mem_point _)))))), ?_⟩
  -- the coordinates agree
  funext i
  have h1 := hnZeq i
  have h2 := heq i
  show z0 i + (nZ i + eZ i) + e i = (toReal (PolyZonotope.midpoint A.c B.c i)
      + ∑ l : Fin (A.h + A.h + 1), toReal (PolyZonotope.step_encloseGen A.c B.c A.G
          (fun l => B.G (Fin.cast hh.symm l)) l i)
        * Real.PolyZonotope.monomial (PolyZonotope.step_encloseE A.E) (Fin.snoc a σ) l)
    + (∑ j, toReal (Z.G j i) * β' j) + ((e i + d i) + (f i + (eZ i + toReal (Z.c i))))
  rw [hz0 i, h1, h2]
  ring


-- =======================================  MAIN THEOREM  ======================================= --

theorem PolyZonotope.encloseShared_fiber (A B : PolyZonotope (Vec 𝕋 n)) (hp : B.p = A.p)
    (hh : B.h = A.h) (hE : HEq B.E A.E) {a : Fin A.p → ℝ} (ha : ∀ k, |a k| ≤ 1)
    {x y : Vec ℝ n} (hx : x ∈ A.fiber a) (hy : y ∈ B.fiber fun k => a (Fin.cast hp k))
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) : -- --- CONCL ---
    lam • x + (1 - lam) • y ∈ (A.encloseShared B hh).fiber (Fin.snoc a (2 * lam - 1))
    := by -- --- PROOF ---
  obtain ⟨p₂, h₂, q₂, c₂, G₂, E₂, GI₂, I₂⟩ := B
  simp only at hp hh hE hy
  subst hp
  subst hh
  have hE' := eq_of_heq hE
  subst hE'
  obtain ⟨β, hβ, e, he, rfl⟩ := hx
  obtain ⟨β', hβ', e', he', rfl⟩ := hy
  have hσ : |2 * lam - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hlam.1], by linarith [hlam.2]⟩
  -- the independent parts combine in the enclosure of the independent parts
  have hzi : lam • (fun i => ∑ j, toReal (A.GI j i) * β j)
      + (1 - lam) • (fun i => ∑ j, toReal (GI₂ j i) * β' j) ∈ (Zonotope.encloseCut
      (⟨A.q, fun _ => zero, A.GI, Interval.origin n⟩ : Zonotope (Vec 𝕋 n))
      ⟨q₂, fun _ => zero, GI₂, Interval.origin n⟩).toSet :=
    Zonotope.encloseCut_outer _ _ ⟨_,
      PolyZonotope.aux_ind_mem A.GI hβ, _, PolyZonotope.aux_ind_mem GI₂ hβ', lam, hlam, rfl⟩
  -- the error boxes combine in the linear combination of the two boxes
  have hee : lam • e + (1 - lam) • e' ∈ (A.I_error.linComb I₂).toSet :=
    Interval.linComb_outer _ _ ⟨e, he, e', he', lam, hlam, rfl⟩
  -- assemble the enclosure from the combined parts
  have := PolyZonotope.aux_assemble A ⟨A.p, A.h, q₂, c₂, G₂, A.E, GI₂, I₂⟩ rfl ha
    (σ := 2 * lam - 1) hσ hzi hee (z0 := lam • (fun i => toReal (A.c i)
      + ∑ l, toReal (A.G l i) * Real.PolyZonotope.monomial A.E a l)
      + (1 - lam) • (fun i => toReal (c₂ i)
      + ∑ l, toReal (G₂ l i) * Real.PolyZonotope.monomial A.E a l)) (fun i => by
        simp only [Fin.cast_eq_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hs : ∀ l : Fin A.h, ((toReal (A.G l i) + toReal (G₂ l i)) / 2
            + (2 * lam - 1) * ((toReal (A.G l i) - toReal (G₂ l i)) / 2))
            * Real.PolyZonotope.monomial A.E a l
            = lam * (toReal (A.G l i) * Real.PolyZonotope.monomial A.E a l)
              + (1 - lam) * (toReal (G₂ l i) * Real.PolyZonotope.monomial A.E a l) :=
          fun l => by ring
        rw [Finset.sum_congr rfl fun l _ => hs l, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum]
        ring)
  convert this using 1
  funext i
  simp only [Fin.cast_eq_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
