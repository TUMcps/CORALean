module

public import CORALean.ContSet.Conversion.Float.Operations.Taylm_to_PolyZonotopeCora
public import CORALean.ContSet.Interval.Float.Theorems.HalveOuter
public import CORALean.ContSet.Interval.Float.Theorems.QuotientOuter
public import CORALean.ContSet.PolyZonotope.Float.Theorems.ConstructOuter
public import CORALean.ContSet.PolyZonotope.Float.Theorems.MemNominalSet
public import CORALean.ContSet.Taylm.Real.Theorems.Basic
public import CORALean.ContSet.Taylm.Real.Theorems.PolyOfFilter

@[expose] public section

/-!
# CORA.cpp's polynomial zonotope of an array of Taylor models holds the models

A point of the models is, in coordinate `i`, the constant terms, those of degree at least `1` and
a rest in the remainder `[l, u]` widened by the error box `[a, b]`. The constants and the midpoint
`(l + u) / 2` lie between the two rounded centers, the rest less the midpoint is a multiple of the
radius `(u - l) / 2` in `[-1, 1]` plus an error between `a` and `b`, and
`PolyZonotope.construct_outer` keeps the set.

## Inputs
* `T` – Taylor models, one per coordinate
* `order` – the order of the exponent columns

## Hypotheses
* none

## Conclusion
* the set of the models lies in the polynomial zonotope
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {k m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- `2` lies between the two roundings of `1 + 1`, so the halved box holds the half. -/
private theorem Interval.aux_halveCora_outer {I : Interval (Vec 𝕋 m)} {x : Vec ℝ m}
    (hx : x ∈ I.toSet) : -- --- CONCL ---
    (fun i => x i / 2) ∈ I.halveCora.toSet := by -- --- PROOF ---
  unfold Interval.halveCora
  split_ifs with h
  · refine Interval.quotient_outer I _ (fun _ => Or.inl h) (y := fun _ => 2) hx fun _ => ?_
    have h1 := addDown_le_add (one : 𝕋) one
    have h2 := add_le_addUp (one : 𝕋) one
    rw [toReal_one] at h1 h2
    exact ⟨h1.trans (show (1 : ℝ) + 1 ≤ 2 by norm_num),
      le_trans (show (2 : ℝ) ≤ 1 + 1 by norm_num) h2⟩
  · have := Interval.halve_outer hx
    have he : (1 / 2 : ℝ) • x = fun i => x i / 2 := by
      funext i
      simp [div_eq_inv_mul]
    rwa [he] at this

/-- The constants added to a bracket stay in the bracket. -/
private theorem Taylm.aux_const_bracket (L : List (𝕋 × (Fin k → ℕ))) : -- --- CONCL ---
    ∀ (acc : 𝕋 × 𝕋) (s : ℝ), toReal acc.1 ≤ s → s ≤ toReal acc.2 →
      let r := L.foldl (fun acc a => (addDown acc.1 a.1, addUp acc.2 a.1)) acc
      toReal r.1 ≤ s + (L.map fun a => toReal a.1).sum ∧
        s + (L.map fun a => toReal a.1).sum ≤ toReal r.2 := by -- --- PROOF ---
  induction L with
  | nil => intro acc s h1 h2; simpa using ⟨h1, h2⟩
  | cons a L ih =>
    intro acc s h1 h2
    have := ih (addDown acc.1 a.1, addUp acc.2 a.1) (s + toReal a.1)
      ((addDown_le_add _ _).trans (by linarith)) (le_trans (by linarith) (add_le_addUp _ _))
    simpa [add_assoc] using this

/-- The generators of coordinate `i`, one per term of the lists `F`, add up to the polynomial of the
list `F i`. -/
private theorem Taylm.aux_generators (F : Fin m → List (𝕋 × (Fin k → ℕ))) (t : Vec ℝ k)
    (i : Fin m) : -- --- CONCL ---
    let L : List (Fin m × 𝕋 × (Fin k → ℕ)) :=
      (List.finRange m).flatMap fun i => (F i).map fun a => (i, a.1, a.2)
    ∑ l : Fin L.length, toReal (if (L.get l).1 = i then (L.get l).2.1 else zero) *
        Real.PolyZonotope.monomial (fun j l => (L.get l).2.2 j) t l
      = Real.Taylm.polyOf ((F i).map fun a => (toReal a.1, a.2)) t := by -- --- PROOF ---
  intro L
  set g : Fin m × 𝕋 × (Fin k → ℕ) → ℝ := fun x =>
    if x.1 = i then toReal x.2.1 * Real.Taylm.monomial x.2.2 t else 0 with hg
  -- a sum over the generator indices is a sum over the list
  have h1 : ∀ l : Fin L.length, toReal (if (L.get l).1 = i then (L.get l).2.1 else zero) *
      Real.PolyZonotope.monomial (fun j l => (L.get l).2.2 j) t l = g (L.get l) := by
    intro l
    simp only [hg, Real.PolyZonotope.monomial, Real.Taylm.monomial]
    split_ifs
    · rfl
    · simp [toReal_zero]
  have h2 : ∑ l : Fin L.length, g (L.get l) = (L.map g).sum := by
    rw [← List.sum_ofFn]
    congr 1
    exact List.ext_get (by simp) fun k h1 h2 => by simp
  rw [Finset.sum_congr rfl fun l _ => h1 l, h2]
  -- coordinate `i` collects the terms of its own list
  have h3 : ∀ i', (((F i').map fun a => (i', a.1, a.2)).map g).sum =
      if i' = i then Real.Taylm.polyOf ((F i).map fun a => (toReal a.1, a.2)) t else 0 := by
    intro i'
    by_cases h : i' = i
    · subst h
      simp [hg, Real.Taylm.polyOf, Function.comp_def]
    · simp [hg, h, Function.comp_def]
  simp only [L, List.flatMap, List.map_flatten, List.sum_flatten, List.map_map]
  rw [List.map_congr_left (g := fun i' => if i' = i then
    Real.Taylm.polyOf ((F i).map fun a => (toReal a.1, a.2)) t else 0) fun i' _ => by
      simpa [Function.comp_def] using h3 i', ← List.ofFn_eq_map, List.sum_ofFn]
  simp

/-- A rest within `r` and an error box, split into a multiple of `r` and an error. -/
private theorem Taylm.aux_split {a b r s : ℝ} (hab : a ≤ b) (h1 : -r + a ≤ s)
    (h2 : s ≤ r + b) : -- --- CONCL ---
    ∃ β ε : ℝ, |β| ≤ 1 ∧ a ≤ ε ∧ ε ≤ b ∧ s = r * β + ε := by -- --- PROOF ---
  rcases le_or_gt r 0 with hr | hr
  · exact ⟨0, s, by simp, by linarith, by linarith, by simp⟩
  · refine ⟨(s - max a (min b s)) / r, max a (min b s), ?_, le_max_left _ _,
      max_le hab (min_le_left _ _), ?_⟩
    · rw [abs_div, abs_of_pos hr, div_le_one hr, abs_le]
      constructor
      · rcases le_total a (min b s) with h | h
        · rw [max_eq_right h]
          linarith [min_le_right b s]
        · rw [max_eq_left h]
          linarith
      · rcases le_total b s with h | h
        · rw [min_eq_left h]
          linarith [le_max_right a b]
        · rw [min_eq_right h]
          linarith [le_max_right a s]
    · field_simp
      ring


-- =======================================  MAIN THEOREM  ======================================= --

theorem Taylm.polyZonotopeCora_contains (T : Fin m → Taylm 𝕋 k)
    (order : ℕ → Array (Array ℕ) → Array ℕ) : -- --- CONCL ---
    Taylm.toSet T ⊆ (Taylm.polyZonotopeCora T order).toSet := by -- --- PROOF ---
  rintro x ⟨t, ht, hx⟩
  unfold Taylm.polyZonotopeCora
  extract_lets isConst gens cst mid cD cU rad GI P
  refine PolyZonotope.construct_outer P order ?_
  -- the constant terms of coordinate `i`, between their rounded sums
  set κ : Fin m → ℝ := fun i =>
    Real.Taylm.polyOf (((T i).terms.filter isConst).map fun a => (toReal a.1, a.2)) t with hκ
  have hcst : ∀ i, toReal (cst i).1 ≤ κ i ∧ κ i ≤ toReal (cst i).2 := by
    intro i
    have h := Taylm.aux_const_bracket ((T i).terms.filter isConst) (zero, zero) 0
      toReal_zero.le toReal_zero.ge
    have hs : κ i = 0 + (((T i).terms.filter isConst).map fun a => toReal a.1).sum := by
      simp only [hκ, Real.Taylm.polyOf, List.map_map, zero_add]
      refine congrArg _ (List.map_congr_left fun a ha => ?_)
      have h0 : a.2 = 0 := by
        funext j
        have := (List.mem_filter.mp ha).2
        simpa using List.all_eq_true.mp this j (List.mem_finRange j)
      simp [h0, Real.Taylm.monomial_zero]
    rw [hs]
    exact h
  -- the midpoint and the radius of the remainder
  set μ : Fin m → ℝ := fun i => (toReal (T i).rem.inf + toReal (T i).rem.sup) / 2 with hμ
  have hmid : ∀ i, toReal (mid.inf i) ≤ μ i ∧ μ i ≤ toReal (mid.sup i) := fun i =>
    Interval.aux_halveCora_outer (x := fun i => toReal (T i).rem.inf + toReal (T i).rem.sup)
      (fun i => ⟨addDown_le_add _ _, add_le_addUp _ _⟩) i
  have hrad : ∀ i, (toReal (T i).rem.sup - toReal (T i).rem.inf) / 2 ≤ toReal (rad.sup i) :=
    fun i => (Interval.aux_halveCora_outer
      (x := fun i => toReal (T i).rem.sup - toReal (T i).rem.inf)
      (fun i => ⟨subDown_le_sub _ _, sub_le_subUp _ _⟩) i).2
  -- the rest of coordinate `i`, a multiple of the radius plus an error
  set ν : Fin m → ℝ := fun i =>
    Real.Taylm.polyOf (((T i).terms.filter fun a => !isConst a).map fun a => (toReal a.1, a.2)) t
    with hν
  have hrest : ∀ i, ∃ β ε : ℝ, |β| ≤ 1 ∧
      min (toReal (T i).I_error.inf) (toReal (T i).I_error.sup) ≤ ε ∧
      ε ≤ max (toReal (T i).I_error.inf) (toReal (T i).I_error.sup) ∧
      x i - κ i - ν i - μ i = toReal (rad.sup i) * β + ε := by
    intro i
    have h : toReal (T i).rem.inf + toReal (T i).I_error.inf ≤ x i - (T i).inflated.poly t ∧
      x i - (T i).inflated.poly t ≤ toReal (T i).rem.sup + toReal (T i).I_error.sup := hx i
    have hp : (T i).inflated.poly t = κ i + ν i := by
      have := Real.Taylm.polyOf_filter ((T i).terms.map fun a => (toReal a.1, a.2))
        (fun a => (List.finRange k).all fun j => a.2 j == 0) t
      simpa [Real.Taylm.poly, Taylm.inflated, hκ, hν, List.filter_map, Function.comp_def, isConst]
        using this
    -- the remainder about its midpoint, widened by the error box
    rw [hp] at h
    have hr := hrad i
    have h1 := min_le_left (toReal (T i).I_error.inf) (toReal (T i).I_error.sup)
    have h2 := le_max_right (toReal (T i).I_error.inf) (toReal (T i).I_error.sup)
    refine Taylm.aux_split (min_le_max) ?_ ?_ <;> simp only [hμ] <;> linarith [h.1, h.2]
  choose β ε hβ hε₁ hε₂ hsum using hrest
  refine ⟨fun i => toReal (cU i) + ν i + toReal (rad.sup i) * β i,
    PolyZonotope.mem_nominalSet_iff.mpr ⟨t, β, fun j => ht j, hβ, fun i => ?_⟩,
    fun i => ε i + (κ i + μ i - toReal (cU i)), fun i => ?_, ?_⟩
  · -- the generators of coordinate `i`, then its independent one
    have h1 : ∑ l, toReal (P.G l i) * Real.PolyZonotope.monomial P.E t l = ν i :=
      Taylm.aux_generators (fun i => (T i).terms.filter fun a => !isConst a) t i
    have h2 : ∑ j, toReal (P.GI j i) * β j = toReal (rad.sup i) * β i := by
      have : ∀ j : Fin m, toReal (P.GI j i) * β j =
          if j = i then toReal (rad.sup i) * β i else 0 := by
        intro j
        by_cases h : j = i
        · subst h
          simp [P, GI]
        · simp [P, GI, h, toReal_zero]
      show ∑ j : Fin m, toReal (P.GI j i) * β j = _
      rw [Finset.sum_congr rfl fun j _ => this j]
      simp
    exact (congrArg₂ (fun u v => toReal (cU i) + u + v) h1 h2).symm
  · -- the error of the rest and the gap of the center
    have hD := addDown_le_add (cst i).1 (mid.inf i)
    have hU := add_le_addUp (cst i).2 (mid.sup i)
    have h1 : toReal (cD i) ≤ κ i + μ i := hD.trans (add_le_add (hcst i).1 (hmid i).1)
    have h2 : κ i + μ i ≤ toReal (cU i) := (add_le_add (hcst i).2 (hmid i).2).trans hU
    have h3 := subDown_le_sub (cD i) (cU i)
    have h4 := addDown_le_add (subDown (cD i) (cU i))
      (minimum (T i).I_error.inf (T i).I_error.sup)
    rw [toReal_minimum] at h4
    show toReal (addDown (subDown (cD i) (cU i)) (minimum (T i).I_error.inf (T i).I_error.sup)) ≤
      ε i + (κ i + μ i - toReal (cU i)) ∧ ε i + (κ i + μ i - toReal (cU i)) ≤
        toReal (maximum (T i).I_error.inf (T i).I_error.sup)
    rw [toReal_maximum]
    constructor <;> linarith [hε₁ i, hε₂ i]
  · funext i
    have := hsum i
    show toReal (cU i) + ν i + toReal (rad.sup i) * β i + (ε i + (κ i + μ i - toReal (cU i))) = x i
    linarith

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
