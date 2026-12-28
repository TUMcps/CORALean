module

public import CORALean.ContSet.Zonotope.Float.Operations.ReduceUnderApproxSumCora
public import CORALean.ContSet.Zonotope.Float.Theorems.Basic
public import CORALean.Global.Float.Instances.Real.Instances
public import CORALean.Global.StepOf

@[expose] public section

/-!
# CORA.cpp's under-approximation by summed generators is inner, at the reals

Dropping a generator, reordering them and replacing several by their signed sum each only remove
points: the merged coefficient is one coefficient for all of them.

## Inputs
* `Z` – zonotope over the reals
* `ρ` – order to reduce to

## Hypotheses
* none

## Conclusion
* the reduced set lies in the input set
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The points a list of generators adds to the center. -/
private def Zonotope.aux_span (L : List (Vec ℝ n)) (s : Set (Vec ℝ n)) : Set (Vec ℝ n) :=
  L.foldr (fun g s => {x | ∃ t : ℝ, |t| ≤ 1 ∧ ∃ y ∈ s, x = t • g + y}) s

/-- The span grows with what it starts from. -/
private theorem Zonotope.aux_span_mono (L : List (Vec ℝ n)) {s s' : Set (Vec ℝ n)}
    (h : s ⊆ s') : -- --- CONCL ---
    Zonotope.aux_span L s ⊆ Zonotope.aux_span L s' := by -- --- PROOF ---
  induction L with
  | nil => exact h
  | cons g L ih =>
    rintro x ⟨t, ht, y, hy, rfl⟩
    exact ⟨t, ht, y, ih hy, rfl⟩

/-- The order of the generators does not matter. -/
private theorem Zonotope.aux_span_perm {L L' : List (Vec ℝ n)} (h : L.Perm L')
    (s : Set (Vec ℝ n)) : -- --- CONCL ---
    Zonotope.aux_span L s = Zonotope.aux_span L' s := by -- --- PROOF ---
  refine h.foldr_eq' (fun a _ b _ u => ?_) s
  ext x
  constructor
  all_goals
    rintro ⟨t, ht, y, ⟨t', ht', z, hz, rfl⟩, rfl⟩
    exact ⟨t', ht', _, ⟨t, ht, z, hz, rfl⟩, add_left_comm _ _ _⟩

/-- Fewer generators, fewer points. -/
private theorem Zonotope.aux_span_sublist {L L' : List (Vec ℝ n)}
    (h : L.Sublist L') : -- --- CONCL ---
    Zonotope.aux_span L {0} ⊆ Zonotope.aux_span L' {0} := by -- --- PROOF ---
  induction h with
  | slnil => exact subset_rfl
  | cons g _ ih =>
    intro x hx
    exact ⟨0, by simp, x, ih hx, by simp⟩
  | cons_cons g _ ih =>
    rintro x ⟨t, ht, y, hy, rfl⟩
    exact ⟨t, ht, y, ih hy, rfl⟩

/-- The signed sum, at any coefficient, is a point of the generators summed. -/
private theorem Zonotope.aux_merge (small : List (Vec ℝ n)) (t : ℝ)
    (ht : |t| ≤ 1) : -- --- CONCL ---
    t • Zonotope.step_mergeCora small ∈ Zonotope.aux_span small {0} := by -- --- PROOF ---
  induction small with
  | nil =>
    change t • Zonotope.step_mergeCora [] ∈ ({0} : Set (Vec ℝ n))
    exact Set.mem_singleton_iff.mpr (funext fun i => mul_zero t)
  -- the first generator takes the coefficient `t` times its sign
  | cons g r ih =>
    set σ : ℝ := if h : 0 < n then Zonotope.step_signCora (g ⟨0, h⟩) else 0 with hσ
    have h1 : |σ| ≤ 1 := by
      rw [hσ]
      split_ifs with h
      · unfold Zonotope.step_signCora
        split_ifs
        · exact (abs_zero (α := ℝ)).trans_le zero_le_one
        · exact abs_one.le
        · exact (abs_neg (1 : ℝ)).trans abs_one |>.le
      · simp
    refine ⟨t * σ, ?_, _, ih, ?_⟩
    · rw [abs_mul]
      exact mul_le_one₀ ht (abs_nonneg _) h1
    · funext i
      change t * (g i * σ + Zonotope.step_mergeCora r i)
        = t * σ * g i + t * Zonotope.step_mergeCora r i
      ring

/-- The span of a list in the coefficient form of a zonotope. -/
private theorem Zonotope.aux_mem_span (L : List (Vec ℝ n)) (x : Vec ℝ n) : -- --- CONCL ---
    x ∈ Zonotope.aux_span L {0}
      ↔ ∃ β : Fin L.length → ℝ, (∀ j, |β j| ≤ 1) ∧ x = ∑ j, β j • L.get j := by -- --- PROOF ---
  -- one generator, one coefficient more
  induction L generalizing x with
  | nil =>
    change x = 0 ↔ ∃ β : Fin 0 → ℝ, _ ∧ x = ∑ j : Fin 0, _
    exact ⟨fun h => ⟨0, fun j => j.elim0, by simpa using h⟩, fun ⟨_, _, h⟩ => by simpa using h⟩
  | cons g L ih =>
    constructor
    · rintro ⟨t, ht, y, hy, rfl⟩
      obtain ⟨β, hβ, rfl⟩ := (ih y).mp hy
      refine ⟨Fin.cons t β, Fin.cases ht hβ, ?_⟩
      exact (Fin.sum_univ_succ (fun j => (Fin.cons t β : Fin (L.length + 1) → ℝ) j
        • (g :: L).get j)).symm
    · rintro ⟨β, hβ, rfl⟩
      refine ⟨β (0 : Fin (L.length + 1)), hβ _, _,
        (ih _).mpr ⟨fun j => β j.succ, fun j => hβ _, rfl⟩, ?_⟩
      exact Fin.sum_univ_succ (fun j : Fin (L.length + 1) => β j • (g :: L).get j)


-- =======================================  MAIN THEOREM  ======================================= --

theorem Zonotope.reduceUnderApproxSumCora_inner (Z : Zonotope (Vec ℝ n))
    (ρ : ℕ) : -- --- CONCL ---
    (Z.reduceUnderApproxSumCora ρ).toSet ⊆ Z.toSet := by -- --- PROOF ---
  -- it suffices that the generators of the result span no more
  have key : ∀ L : List (Vec ℝ n),
      Zonotope.aux_span L {0} ⊆ Zonotope.aux_span ((List.finRange Z.h).map Z.G) {0} →
      (Zonotope.step_ofListCora Z L).toSet ⊆ Z.toSet := by
    rintro L hL _ ⟨z, hz, e, he, rfl⟩
    obtain ⟨β, hβ, h⟩ := Zonotope.mem_nominalSet_iff.mp hz
    have hmem : (fun i => z i - Z.c i) ∈ Zonotope.aux_span L {0} :=
      (Zonotope.aux_mem_span L _).mpr ⟨β, hβ, funext fun i => by
        rw [Finset.sum_apply]
        exact sub_eq_iff_eq_add'.mpr
          ((h i).trans (congrArg _ (Finset.sum_congr rfl fun j _ => mul_comm _ _)))⟩
    -- the same point by the input's generators
    obtain ⟨γ, hγ, h'⟩ := (Zonotope.aux_mem_span _ _).mp (hL hmem)
    have hlen : ((List.finRange Z.h).map Z.G).length = Z.h := by simp
    refine ⟨z, Zonotope.mem_nominalSet_iff.mpr ⟨fun j => γ (Fin.cast hlen.symm j),
      fun j => hγ _, fun i => ?_⟩, e, he, rfl⟩
    have h'i := congrFun h' i
    rw [Finset.sum_apply] at h'i
    refine (sub_eq_iff_eq_add'.mp h'i).trans (congrArg _ ?_)
    exact Fintype.sum_equiv (finCongr hlen) _ _ fun j => by
      have h1 : (List.map Z.G (List.finRange Z.h)).get j = Z.G (Fin.cast hlen j) := by
        simp
        rfl
      change γ j * (List.map Z.G (List.finRange Z.h)).get j i = Z.G (Fin.cast hlen j) i * γ _
      rw [h1, mul_comm]
      rfl
  unfold Zonotope.reduceUnderApproxSumCora
  dsimp only
  split_ifs with hρ
  -- the kept generators, then the merged ones
  · apply key
    set gens := ((List.finRange Z.h).map Z.G).filter Zonotope.step_keepCora with hg
    set sorted := gens.mergeSort fun a b =>
      le (Zonotope.step_lengthSqCora b) (Zonotope.step_lengthSqCora a) with hs
    refine subset_trans ?_ (Zonotope.aux_span_sublist (List.filter_sublist
      (p := Zonotope.step_keepCora)))
    rw [← hg, ← Zonotope.aux_span_perm (List.mergeSort_perm gens fun a b =>
      le (Zonotope.step_lengthSqCora b) (Zonotope.step_lengthSqCora a)), ← hs]
    conv_rhs => rw [← List.take_append_drop (ρ * n - 1) sorted]
    simp only [Zonotope.aux_span, List.foldr_append]
    refine Zonotope.aux_span_mono _ ?_
    rintro x ⟨t, ht, y, hy, rfl⟩
    rw [Set.mem_singleton_iff.mp hy, add_zero]
    exact Zonotope.aux_merge _ t ht
  · exact key _ (Zonotope.aux_span_sublist List.filter_sublist)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
