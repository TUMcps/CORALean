module

public import CORALean.ContDynamics.LinearSys.Definitions.Basic
public import CORALean.ContDynamics.LinearSys.Theorems.VerifyZonoGenSetAppend

@[expose] public section

/-!
# The points of an output set by the factors of its generators

A `LinearSys.VerifyZono` is a zonotope and a box about its center. With the axes of the box as
further generators (`LinearSys.VerifyZono.generators`) every point has factors in `[-1, 1]`, and
every choice of factors is a point.

## Inputs
* `Z` – float zonotope with a box
* `x` – real point

## Hypotheses
* `hr` – the box has no negative width

## Conclusion
* `x` lies in the set exactly if it is the center plus the generators times factors in `[-1, 1]`
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {q : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A point of the span of a list of generators, by its factors. -/
private theorem LinearSys.aux_mem_genSet : -- --- CONCL ---
    ∀ (L : List (Vec 𝕋 q)) (x : Vec ℝ q), x ∈ LinearSys.verifyZonoGenSet (L.map toRealVec) ↔
      ∃ β : Fin L.length → ℝ, (∀ j, |β j| ≤ 1) ∧
        ∀ i, x i = ∑ j, toReal (L[j] i) * β j := by -- --- PROOF ---
  intro L
  induction L with
  | nil =>
    intro x
    simp only [List.map_nil, LinearSys.verifyZonoGenSet, Set.mem_singleton_iff, List.length_nil,
      Finset.univ_eq_empty, Finset.sum_empty]
    exact ⟨fun h => ⟨fun _ => 0, fun j => j.elim0, fun i => by rw [h]; rfl⟩,
      fun ⟨_, _, h⟩ => funext h⟩
  | cons g L ih =>
    intro x
    constructor
    · rintro ⟨β, hβ, y, hy, rfl⟩
      obtain ⟨γ, hγ, h⟩ := (ih y).mp hy
      refine ⟨Fin.cons β γ, fun j => ?_, fun i => ?_⟩
      · refine Fin.cases ?_ (fun j => ?_) j
        · simpa using hβ
        · simpa using hγ j
      · refine Eq.trans ?_ (Fin.sum_univ_succ (n := L.length) _).symm
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h i]
        exact congrArg₂ (· + ·) (mul_comm _ _) rfl
    -- the first factor, and the others for the rest of the list
    · rintro ⟨β, hβ, h⟩
      refine ⟨β 0, hβ 0, fun i => ∑ j : Fin L.length, toReal (L[j] i) * β j.succ,
        (ih _).mpr ⟨fun j => β j.succ, fun j => hβ _, fun i => rfl⟩, funext fun i => ?_⟩
      rw [h i]
      refine (Fin.sum_univ_succ (n := L.length) _).trans ?_
      simp [mul_comm, toRealVec]

/-- The span of the box's axes: every entry within its width, the ones not listed 0. -/
private theorem LinearSys.aux_mem_axes (r : Vec ℝ q) : -- --- CONCL ---
    ∀ (I : List (Fin q)), I.Nodup → ∀ e : Vec ℝ q,
      e ∈ LinearSys.verifyZonoGenSet (I.map fun i k => if k = i then r i else 0) ↔
        (∀ i ∈ I, ∃ β : ℝ, |β| ≤ 1 ∧ e i = β * r i) ∧ ∀ i ∉ I, e i = 0 := by -- --- PROOF ---
  intro I
  induction I with
  | nil =>
    intro _ e
    simp only [List.map_nil, LinearSys.verifyZonoGenSet, Set.mem_singleton_iff]
    exact ⟨fun h => ⟨by simp, fun i _ => by rw [h]; rfl⟩, fun h => funext fun i => h.2 i (by simp)⟩
  | cons a I ih =>
    intro hnd e
    obtain ⟨ha, hI⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons, LinearSys.verifyZonoGenSet, Set.mem_setOf_eq]
    -- the axis `a` sets its entry alone
    constructor
    · rintro ⟨β, hβ, y, hy, rfl⟩
      obtain ⟨h1, h2⟩ := (ih hI y).mp hy
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · rcases List.mem_cons.mp hi with rfl | hi
        · exact ⟨β, hβ, by simp [h2 _ ha]⟩
        · have hne : i ≠ a := fun h => ha (h ▸ hi)
          obtain ⟨γ, hγ, h⟩ := h1 i hi
          exact ⟨γ, hγ, by simp [hne, h]⟩
      · obtain ⟨hne, hi⟩ := not_or.mp (List.mem_cons.not.mp hi)
        simp [hne, h2 i hi]
    -- the factor of `a`, and the point without that entry
    · rintro ⟨h1, h2⟩
      obtain ⟨β, hβ, h⟩ := h1 a List.mem_cons_self
      refine ⟨β, hβ, fun i => if i = a then 0 else e i, (ih hI _).mpr
        ⟨fun i hi => ?_, fun i hi => ?_⟩, funext fun i => ?_⟩
      · have hne : i ≠ a := fun h => ha (h ▸ hi)
        simpa [hne] using h1 i (List.mem_cons_of_mem _ hi)
      · by_cases hia : i = a
        · simp [hia]
        · simpa [hia] using h2 i (List.mem_cons.not.mpr (not_or.mpr ⟨hia, hi⟩))
      · by_cases hia : i = a
        · subst hia; simp [h]
        · simp [hia]

/-- A point of the span of two lists is one of each. -/
private theorem LinearSys.aux_mem_append {L₂ : List (Vec ℝ q)} : -- --- CONCL ---
    ∀ {L₁ : List (Vec ℝ q)} {x : Vec ℝ q}, x ∈ LinearSys.verifyZonoGenSet (L₁ ++ L₂) →
      ∃ y ∈ LinearSys.verifyZonoGenSet L₁,
        ∃ z ∈ LinearSys.verifyZonoGenSet L₂, x = y + z := by -- --- PROOF ---
  intro L₁
  induction L₁ with
  | nil => exact fun {x} hx => ⟨0, rfl, x, hx, (zero_add x).symm⟩
  | cons g L ih =>
    rintro x ⟨β, hβ, w, hw, rfl⟩
    obtain ⟨y, hy, z, hz, rfl⟩ := ih hw
    exact ⟨β • g + y, ⟨β, hβ, y, hy, rfl⟩, z, hz, by rw [add_assoc]⟩


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearSys.VerifyZono.mem_toSet_iff {Z : LinearSys.VerifyZono 𝕋 q}
    (hr : ∀ i, 0 ≤ toReal (Z.r i)) (x : Vec ℝ q) : -- --- CONCL ---
    x ∈ Z.toSet ↔ ∃ β : Fin Z.generators.length → ℝ, (∀ j, |β j| ≤ 1) ∧
      ∀ i, x i = toReal (Z.c i) + ∑ j, toReal (Z.generators[j] i) * β j := by -- --- PROOF ---
  -- the axes with a width; one left out has width 0
  set I := (List.finRange q).filter fun i => !(le (Z.r i) zero && le zero (Z.r i)) with hI
  have hzero : ∀ i ∉ I, toReal (Z.r i) = 0 := fun i hi => by
    rw [hI, List.mem_filter] at hi
    simp only [List.mem_finRange, true_and, Bool.not_eq_true', Bool.not_eq_false,
      Bool.and_eq_true] at hi
    have h1 := toReal_le_of_le hi.1
    have h2 := toReal_le_of_le hi.2
    rw [toReal_zero] at h1 h2
    exact le_antisymm h1 h2
  -- the points of the box, as the span of its axes
  have haxes : (I.map fun i k => if k = i then Z.r i else zero).map toRealVec =
      I.map fun i k => if k = i then toRealVec Z.r i else 0 := by
    rw [List.map_map]
    refine List.map_congr_left fun i _ => funext fun k => ?_
    simp only [Function.comp_apply, toRealVec]
    split_ifs
    · rfl
    · exact toReal_zero
  have hbox : ∀ e : Vec ℝ q, (∀ i, |e i| ≤ toReal (Z.r i)) ↔
      e ∈ LinearSys.verifyZonoGenSet
        ((I.map fun i k => if k = i then Z.r i else zero).map toRealVec) := fun e => by
    rw [haxes]
    refine Iff.trans ?_
      (LinearSys.aux_mem_axes (toRealVec Z.r) I ((List.nodup_finRange q).filter _) e).symm
    -- the factor of a listed entry is `eᵢ / rᵢ`
    constructor
    · refine fun h => ⟨fun i _ => ?_, fun i hi => abs_nonpos_iff.mp (hzero i hi ▸ h i)⟩
      rcases (hr i).eq_or_lt with h0 | hpos
      · refine ⟨0, by simp, ?_⟩
        rw [zero_mul]
        exact abs_nonpos_iff.mp (h0 ▸ h i)
      · refine ⟨e i / toReal (Z.r i), ?_, (div_mul_cancel₀ _ hpos.ne').symm⟩
        rw [abs_div, abs_of_pos hpos]
        exact (div_le_one hpos).mpr (h i)
    -- back: a listed entry by its factor, the others are 0
    · intro h i
      by_cases hi : i ∈ I
      · obtain ⟨β, hβ, he⟩ := h.1 i hi
        rw [he, abs_mul]
        refine (mul_le_of_le_one_left (abs_nonneg _) hβ).trans_eq (abs_of_nonneg (hr i))
      · rw [h.2 i hi, abs_zero]; exact hr i
  -- the generators and the axes together
  have hgen : Z.generators.map toRealVec = Z.G.map toRealVec ++
      (I.map fun i k => if k = i then Z.r i else zero).map toRealVec := List.map_append
  have hsplit : x ∈ Z.toSet ↔ (fun i => x i - toReal (Z.c i)) ∈
      LinearSys.verifyZonoGenSet (Z.generators.map toRealVec) := by
    rw [hgen]
    constructor
    · rintro ⟨y, hy, e, he, rfl⟩
      have := LinearSys.add_mem_verifyZonoGenSet_append hy ((hbox e).mp he)
      convert this using 1
      funext i
      show toReal (Z.c i) + y i + e i - toReal (Z.c i) = y i + e i
      ring
    -- back: one part from the generators, one from the axes
    · intro h
      obtain ⟨y, hy, e, he, h⟩ := LinearSys.aux_mem_append h
      refine ⟨y, hy, e, (hbox e).mpr he, funext fun i => ?_⟩
      have := congrFun h i
      show x i = toReal (Z.c i) + y i + e i
      simp only [Pi.add_apply] at this
      linarith
  rw [hsplit, LinearSys.aux_mem_genSet]
  refine exists_congr fun β => and_congr Iff.rfl (forall_congr' fun i => ?_)
  constructor <;> intro h <;> linarith

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
