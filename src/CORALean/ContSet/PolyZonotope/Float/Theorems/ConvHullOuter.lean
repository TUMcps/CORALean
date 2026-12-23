module

public import CORALean.ContSet.Interval.Float.Theorems.MemPoint
public import CORALean.ContSet.Interval.Float.Theorems.OriginExact
public import CORALean.ContSet.Interval.Float.Theorems.PlusOuter
public import CORALean.ContSet.PolyZonotope.Float.Operations.ConvHull
public import CORALean.ContSet.PolyZonotope.Float.Theorems.CombinationsOuter
public import CORALean.ContSet.PolyZonotope.Float.Theorems.LinCombOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.Convex
public import CORALean.Global.ConvexHullFewPoints
public import CORALean.ContSet.PolyZonotope.Float.Theorems.MemNominalSet
public import CORALean.ContSet.Zonotope.Float.Theorems.LinCombOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.MemNominalSet

@[expose] public section

/-!
# `convHull` contains the convex hull of both operands, over a floating-point scalar

As over ℝ, `Real.PolyZonotope.convexHull_union_subset_convHull`: a point of either operand is a
point of its dependent part plus one of its independent zonotope. The hull of the two parts is on
the segments between combinations of `max n 2` points of each, and `Zonotope.linComb_outer` puts the
zonotopes in `enclose(Z1, Z2)`, which is convex. A sum of the two is in the result because the
zonotope's generators are its independent block, and its rounded center and its error box are in the
error box.

Both operands must denote a point: there is no segment to the empty set.

## Inputs
* `P₁` – first polynomial zonotope
* `P₂` – second polynomial zonotope

## Hypotheses
* `h₁` – first set is nonempty
* `h₂` – second set is nonempty

## Conclusion
* the convex hull of the union is contained in the result
-/

-- Authors:       Claude Sonnet 5.5, Claude Opus 5.6
-- Written:       10-October-2026
-- Last update:   23-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Pointwise FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The zero-centered zonotope of the independent block, as `convHull` builds it. -/
private abbrev PolyZonotope.aux_Z (P : PolyZonotope (Vec 𝕋 n)) : Zonotope (Vec 𝕋 n) :=
  ⟨P.q, fun _ => zero, P.GI, Interval.origin n⟩

/-- The dependent value at `a`, plus an error, is a point of the operand without its independent
block. -/
private theorem PolyZonotope.aux_dep_mem (P : PolyZonotope (Vec 𝕋 n)) {a : Fin P.p → ℝ}
    (ha : ∀ k, |a k| ≤ 1) {e : Vec ℝ n} (he : e ∈ P.I_error.toSet) :
    (fun i => toReal (P.c i) + ∑ l, toReal (P.G l i) * Real.PolyZonotope.monomial P.E a l) + e
      ∈ P.noIndep.toSet :=
  Set.add_mem_add (PolyZonotope.mem_nominalSet_iff.mpr
    ⟨a, Fin.elim0, ha, fun j => j.elim0, fun i => by simp [PolyZonotope.noIndep]; rfl⟩) he


/-- The independent value is a point of the zonotope of the independent block. -/
private theorem PolyZonotope.aux_ind_mem (P : PolyZonotope (Vec 𝕋 n)) {β : Fin P.q → ℝ}
    (hβ : ∀ j, |β j| ≤ 1) : -- --- CONCL ---
    (fun i => ∑ j, toReal (P.GI j i) * β j)
      ∈ (PolyZonotope.aux_Z P).toSet := by -- --- PROOF ---
  have h0 : (0 : Vec ℝ n) ∈ (Interval.origin n : Interval (Vec 𝕋 n)).toSet := by
    rw [Interval.origin_exact]
    exact Set.mem_singleton _
  have hz : (fun i => ∑ j, toReal (P.GI j i) * β j) + 0
      ∈ InflatedContSet.nominalSet (PolyZonotope.aux_Z P)
        + (Interval.origin n : Interval (Vec 𝕋 n)).toSet :=
    Set.add_mem_add (Zonotope.mem_nominalSet_iff.mpr ⟨β, hβ, fun i => by
      simp [toReal_zero]⟩) h0
  rw [add_zero] at hz
  exact hz


/-- The segments between the combinations of the points of the two dependent parts. -/
private theorem PolyZonotope.aux_hull (A B : PolyZonotope (Vec 𝕋 n)) (hA : A.toSet.Nonempty)
    (hB : B.toSet.Nonempty) : -- --- CONCL ---
    convexHull ℝ (A.toSet ∪ B.toSet)
      ⊆ ((A.combinations (max n 2)).linComb (B.combinations (max n 2))).toSet := by -- --- PROOF ---
  intro x hx
  obtain ⟨s, t, hs, ht, hs', ht', y, hy, z, hz, a, b, ha, hb, hab, rfl⟩ :=
    exists_few_mem_convexHull_union hA hB le_rfl hx
  exact PolyZonotope.linComb_outer _ _ ⟨y, (A.combinations_outer _).1 s hs hs' hy, z,
    (B.combinations_outer _).1 t ht ht' hz, a, ⟨ha, by linarith⟩,
    by rw [show 1 - a = b by linarith]⟩


/-- A point of the first zonotope is in `enclose(Z1, Z2)`. -/
private theorem PolyZonotope.aux_zono_left (Z₁ Z₂ : Zonotope (Vec 𝕋 n)) {z : Vec ℝ n}
    (hz : z ∈ Z₁.toSet)
    (h0 : (0 : Vec ℝ n) ∈ Z₂.toSet) : z ∈ (Z₁.linComb Z₂).toSet :=
  Zonotope.linComb_outer Z₁ Z₂ ⟨z, hz, 0, h0, 1, ⟨zero_le_one, le_rfl⟩, by simp⟩

/-- A point of the second zonotope is in `enclose(Z1, Z2)`. -/
private theorem PolyZonotope.aux_zono_right (Z₁ Z₂ : Zonotope (Vec 𝕋 n)) {z : Vec ℝ n}
    (hz : z ∈ Z₂.toSet)
    (h0 : (0 : Vec ℝ n) ∈ Z₁.toSet) : z ∈ (Z₁.linComb Z₂).toSet :=
  Zonotope.linComb_outer Z₁ Z₂ ⟨0, h0, z, hz, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩

/-- A point of the segments plus a point of `enclose(Z1, Z2)` is a point of the result. -/
private theorem PolyZonotope.aux_assemble (P₁ P₂ : PolyZonotope (Vec 𝕋 n)) {d z : Vec ℝ n}
    (hd : d ∈ ((P₁.noIndep.combinations (max n 2)).linComb
      (P₂.noIndep.combinations (max n 2))).toSet)
    (hz : z ∈ ((PolyZonotope.aux_Z P₁).linComb (PolyZonotope.aux_Z P₂)).toSet)
    : -- --- CONCL ---
    d + z ∈ (P₁.convHull P₂).toSet := by -- --- PROOF ---
  obtain ⟨nR, hnR, eR, heR, rfl⟩ := hd
  obtain ⟨nZ, hnZ, eZ, heZ, rfl⟩ := hz
  obtain ⟨aR, βR, haR, -, hR⟩ := PolyZonotope.mem_nominalSet_iff.mp hnR
  obtain ⟨β, hβ, hZ⟩ := Zonotope.mem_nominalSet_iff.mp hnZ
  -- no independent generator is left in the segments
  haveI : IsEmpty (Fin ((P₁.noIndep.combinations (max n 2)).linComb
      (P₂.noIndep.combinations (max n 2))).q) := by
    show IsEmpty (Fin ((P₁.noIndep.combinations _).q + (P₂.noIndep.combinations _).q))
    rw [(P₁.noIndep.combinations_outer _).2 rfl, (P₂.noIndep.combinations_outer _).2 rfl]
    exact inferInstanceAs (IsEmpty (Fin 0))
  refine Set.mem_add.mpr ⟨_, PolyZonotope.mem_nominalSet_iff.mpr
    ⟨aR, β, haR, hβ, fun i => rfl⟩, _, Interval.plus_outer _ _
      (Set.add_mem_add heR (Interval.plus_outer _ _ (Set.add_mem_add heZ
        (Interval.mem_point _)))), ?_⟩
  funext i
  have h1 := hR i
  have h2 := hZ i
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h1
  dsimp only [PolyZonotope.convHull]
  have h3 : ∀ v : Vec 𝕋 n, toRealVec v i = toReal (v i) := fun v => rfl
  simp only [Pi.add_apply, h1, h2, RealImage.realImage, h3]
  -- the same six terms, in another order (the sums agree by unfolding `convHull`)
  have key : ∀ x sZ eR eZ cZ : ℝ, x + sZ + (eR + (eZ + cZ)) = x + eR + (cZ + sZ + eZ) :=
    fun x sZ eR eZ cZ => by ring
  exact key _ _ _ _ _


/-- The origin is in the zonotope of the independent block. -/
private theorem PolyZonotope.aux_zero_mem (P : PolyZonotope (Vec 𝕋 n)) :
    (0 : Vec ℝ n) ∈ (PolyZonotope.aux_Z P).toSet := by
  have h := PolyZonotope.aux_ind_mem P (β := fun _ => 0) (fun _ => by simp)
  simp only [mul_zero, Finset.sum_const_zero] at h
  exact h

/-- A point of an operand is a dependent point with an error, plus an independent one. -/
private theorem PolyZonotope.aux_decomp (P : PolyZonotope (Vec 𝕋 n)) {x : Vec ℝ n}
    (hx : x ∈ P.toSet) : -- --- CONCL ---
    ∃ d z : Vec ℝ n, x = d + z ∧ d ∈ P.noIndep.toSet ∧
      z ∈ (PolyZonotope.aux_Z P).toSet := by -- --- PROOF ---
  obtain ⟨nx, hn, e, he, rfl⟩ := Set.mem_add.mp hx
  obtain ⟨a, β, ha, hβ, hnx⟩ := PolyZonotope.mem_nominalSet_iff.mp hn
  refine ⟨_, _, ?_, PolyZonotope.aux_dep_mem P ha he, PolyZonotope.aux_ind_mem P hβ⟩
  funext i
  simp only [Pi.add_apply, hnx i]
  ring


-- =======================================  MAIN THEOREM  ======================================= --

theorem PolyZonotope.convHull_outer (P₁ P₂ : PolyZonotope (Vec 𝕋 n)) (h₁ : P₁.toSet.Nonempty)
    (h₂ : P₂.toSet.Nonempty) : -- --- CONCL ---
    convexHull ℝ (P₁.toSet ∪ P₂.toSet) ⊆ (P₁.convHull P₂).toSet := by -- --- PROOF ---
  obtain ⟨d₁, -, -, hd₁, -⟩ := PolyZonotope.aux_decomp P₁ h₁.some_mem
  obtain ⟨d₂, -, -, hd₂, -⟩ := PolyZonotope.aux_decomp P₂ h₂.some_mem
  -- the union is in the hull of the dependent parts plus the enclosing zonotope
  have hsub : P₁.toSet ∪ P₂.toSet ⊆ convexHull ℝ (P₁.noIndep.toSet ∪ P₂.noIndep.toSet)
      + ((PolyZonotope.aux_Z P₁).linComb (PolyZonotope.aux_Z P₂)).toSet := by
    rintro x (hx | hx)
    · obtain ⟨d, z, rfl, hd, hz⟩ := PolyZonotope.aux_decomp P₁ hx
      exact ⟨d, subset_convexHull ℝ _ (Or.inl hd), z,
        PolyZonotope.aux_zono_left _ _ hz (PolyZonotope.aux_zero_mem P₂), rfl⟩
    · obtain ⟨d, z, rfl, hd, hz⟩ := PolyZonotope.aux_decomp P₂ hx
      exact ⟨d, subset_convexHull ℝ _ (Or.inr hd), z,
        PolyZonotope.aux_zono_right _ _ hz (PolyZonotope.aux_zero_mem P₁), rfl⟩
  refine (convexHull_min hsub ((convex_convexHull ℝ _).add (Zonotope.convex_toSet _))).trans ?_
  rintro _ ⟨d, hd, z, hz, rfl⟩
  exact PolyZonotope.aux_assemble P₁ P₂
    (PolyZonotope.aux_hull _ _ ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩ hd) hz

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
