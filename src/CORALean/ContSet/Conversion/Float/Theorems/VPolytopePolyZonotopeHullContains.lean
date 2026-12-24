module

public import CORALean.ContSet.Conversion.Float.Operations.VPolytope_to_PolyZonotopeHull
public import CORALean.ContSet.ContSet.Theorems.ConvexHullUnionEqSetLinComb
public import CORALean.ContSet.Interval.Float.Theorems.PlusOuter
public import CORALean.ContSet.PolyZonotope.Float.Theorems.LinCombOuter
public import CORALean.ContSet.PolyZonotope.Float.Theorems.MemNominalSet

@[expose] public section

/-!
# The hull built pair by pair contains the polytope

Each set of a level holds a convex, nonempty part of the hull, and the parts together hold every
vertex; `linComb` holds the hull of two such parts.

## Inputs
* `P` – polytope in vertex form

## Hypotheses
* `hk` – at least one vertex

## Conclusion
* every point of `P` is in the result
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Pointwise FloatOps SoundFloatArithmetic InflatedContSet

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- `K` is a nonempty convex part of the set of `pZ`. -/
private def PolyZonotope.aux_Holds (pZ : PolyZonotope (Vec 𝕋 n)) (K : Set (Vec ℝ n)) : Prop :=
  K.Nonempty ∧ Convex ℝ K ∧ K ⊆ pZ.toSet

/-- One level halves the list and keeps every point of the parts. -/
private theorem PolyZonotope.aux_hullLevel (l : List (PolyZonotope (Vec 𝕋 n)))
    (Ks : List (Set (Vec ℝ n)))
    (h : List.Forall₂ PolyZonotope.aux_Holds l Ks) : -- --- CONCL ---
    (PolyZonotope.hullLevel l).length = (l.length + 1) / 2 ∧
      ∃ Ks' : List (Set (Vec ℝ n)),
        List.Forall₂ PolyZonotope.aux_Holds (PolyZonotope.hullLevel l) Ks' ∧
        ∀ K ∈ Ks, ∃ K' ∈ Ks', K ⊆ K' := by -- --- PROOF ---
  -- two sets at a time; a list of at most one set stays
  match l, Ks, h with
    | [], _, h => exact ⟨by simp [PolyZonotope.hullLevel], _,
        by simpa [PolyZonotope.hullLevel] using h,
        fun K hK => ⟨K, hK, subset_rfl⟩⟩
    | [_], _, h => exact ⟨by simp [PolyZonotope.hullLevel], _,
        by simpa [PolyZonotope.hullLevel] using h,
        fun K hK => ⟨K, hK, subset_rfl⟩⟩
    | a :: b :: l, _, .cons (b := K₁) ha (.cons (b := K₂) (l₂ := Ks) hb h) =>
      obtain ⟨hlen, Ks', hKs', hsub⟩ := PolyZonotope.aux_hullLevel l Ks h
      -- the first two sets joined hold the hull of their two parts
      have hhull : convexHull ℝ (K₁ ∪ K₂) ⊆ (a.linComb b).toSet := by
        rw [convexHull_union_eq_setLinComb ha.1 hb.1 ha.2.1 hb.2.1]
        refine subset_trans ?_ (PolyZonotope.linComb_outer a b)
        rintro x ⟨y₁, hy₁, y₂, hy₂, lam, hlam, rfl⟩
        exact ⟨y₁, ha.2.2 hy₁, y₂, hb.2.2 hy₂, lam, hlam, rfl⟩
      refine ⟨by simp only [PolyZonotope.hullLevel, List.length_cons, hlen]; omega,
        convexHull ℝ (K₁ ∪ K₂) :: Ks', .cons ⟨?_, convex_convexHull ℝ _, hhull⟩ hKs', ?_⟩
      · exact (ha.1.mono Set.subset_union_left).convexHull
      -- every old part lies in a new one
      · intro K hK
        rcases List.mem_cons.mp hK with rfl | hK
        · exact ⟨_, List.mem_cons_self .., subset_trans Set.subset_union_left
            (subset_convexHull ℝ _)⟩
        rcases List.mem_cons.mp hK with rfl | hK
        · exact ⟨_, List.mem_cons_self .., subset_trans Set.subset_union_right
            (subset_convexHull ℝ _)⟩
        · obtain ⟨K', hK', h'⟩ := hsub K hK
          exact ⟨K', List.mem_cons_of_mem _ hK', h'⟩

/-- Enough levels leave one set, which still holds every point of the parts. -/
private theorem PolyZonotope.aux_hullLevels (k : ℕ) : -- --- CONCL ---
    ∀ (l : List (PolyZonotope (Vec 𝕋 n))) (Ks : List (Set (Vec ℝ n))),
      List.Forall₂ PolyZonotope.aux_Holds l Ks → l ≠ [] → l.length ≤ k + 1 →
      ∃ pZ K, PolyZonotope.hullLevels k l = [pZ] ∧ PolyZonotope.aux_Holds pZ K ∧
        ∀ K' ∈ Ks, K' ⊆ K := by -- --- PROOF ---
  induction k with
  | zero =>
    intro l Ks h hne hlen
    match l, Ks, h with
    | [], _, _ => exact absurd rfl hne
    | [a], _, .cons (b := K) ha .nil =>
      exact ⟨a, K, rfl, ha, fun K' hK' => (List.mem_singleton.mp hK').le⟩
    | _ :: _ :: _, _, _ => simp at hlen
  | succ k ih =>
    intro l Ks h hne hlen
    obtain ⟨hl, Ks', hKs', hsub⟩ := PolyZonotope.aux_hullLevel l Ks h
    have hpos : 0 < l.length := List.length_pos_iff.mpr hne
    obtain ⟨pZ, K, he, hK, hall⟩ := ih _ Ks' hKs'
      (List.length_pos_iff.mp (by omega)) (by omega)
    refine ⟨pZ, K, he, hK, fun K' hK' => ?_⟩
    obtain ⟨K'', hK'', h''⟩ := hsub K' hK'
    exact subset_trans h'' (hall K'' hK'')


-- =======================================  MAIN THEOREM  ======================================= --

theorem VPolytope.polyZonotopeHull_contains (P : VPolytope (Vec 𝕋 n))
    (hk : 0 < P.k) : -- --- CONCL ---
    P.toSet ⊆ P.polyZonotopeHull.toSet := by -- --- PROOF ---
  -- every vertex is its point set
  set pts : Fin P.k → Set (Vec ℝ n) := fun i => {toRealVec (P.V i)} with hpts
  have hpoint : ∀ i, PolyZonotope.aux_Holds (PolyZonotope.pointSet (P.V i)) (pts i) :=
    fun i => by
    refine ⟨Set.singleton_nonempty _, convex_singleton _, fun x hx => ?_⟩
    refine ⟨x, PolyZonotope.mem_nominalSet_iff.mpr ⟨fun k => k.elim0, fun j => j.elim0,
      fun k => k.elim0, fun j => j.elim0, fun r => ?_⟩, 0, ?_, add_zero _⟩
    · rw [Set.mem_singleton_iff.mp hx]
      show _ = _ + (∑ l : Fin 0, _) + ∑ j : Fin 0, _
      simp [toRealVec, PolyZonotope.pointSet]
    · exact fun r => ⟨le_of_eq toReal_zero, le_of_eq toReal_zero.symm⟩
  have hall : List.Forall₂ PolyZonotope.aux_Holds
      (List.ofFn fun i => PolyZonotope.pointSet (P.V i)) (List.ofFn pts) := by
    refine List.forall₂_iff_get.mpr ⟨by simp, fun i h₁ h₂ => ?_⟩
    simpa using hpoint ⟨i, by simpa using h₁⟩
  obtain ⟨pZ, K, he, hK, hsub⟩ := PolyZonotope.aux_hullLevels P.k _ _ hall
    (List.length_pos_iff.mp (by simpa using hk)) (by simp)
  -- the one set left is the result's, before the error box
  have hres : P.polyZonotopeHull = { pZ with I_error := pZ.I_error.plus P.I_error } := by
    unfold VPolytope.polyZonotopeHull
    rw [he]
    rfl
  -- the hull of the vertices lies in the one set left
  have hhull : convexHull ℝ (Set.range fun i => toRealVec (P.V i)) ⊆ pZ.toSet := by
    refine subset_trans (convexHull_min ?_ hK.2.1) hK.2.2
    rintro _ ⟨i, rfl⟩
    exact hsub (pts i) (by simp [List.mem_ofFn]) rfl
  -- a point of the polytope: the hull's point plus the error box's
  rintro _ ⟨y, hy, f, hf, rfl⟩
  have hy' : y ∈ convexHull ℝ (Set.range fun i => toRealVec (P.V i)) := by
    obtain ⟨β, hβ, h1, rfl⟩ := hy
    exact (convex_convexHull ℝ _).sum_mem (fun j _ => hβ j) h1
      fun j _ => subset_convexHull ℝ _ ⟨j, rfl⟩
  obtain ⟨z, hz, g, hg, hsum⟩ := hhull hy'
  rw [hres]
  refine ⟨z, hz, g + f, Interval.plus_outer _ _ (Set.add_mem_add hg hf), ?_⟩
  show z + (g + f) = y + f
  rw [← add_assoc]
  exact congrArg (· + f) hsum

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
