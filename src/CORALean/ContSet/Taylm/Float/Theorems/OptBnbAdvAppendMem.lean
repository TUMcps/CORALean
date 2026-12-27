module

public import CORALean.ContSet.Taylm.Float.Operations.OptBnbAdvAppend
public import CORALean.ContSet.Taylm.Float.Theorems.BnbSearchMem
public import CORALean.ContSet.Taylm.Float.Theorems.BoundsMonoMem
public import CORALean.ContSet.Taylm.Float.Theorems.ExistsScaledOfIsInBox
public import CORALean.ContSet.Taylm.Float.Theorems.HalveFirstWidestHas
public import CORALean.ContSet.Taylm.Float.Theorems.ReexpandMergedOuter
public import CORALean.Global.StepOf

@[expose] public section

/-!
# The advanced branch and bound in CORA.cpp's order encloses the range

The re-expanded model holds the value at the point's coordinates in the box
(`exists_scaled_of_isInBox`), and a step keeps a piece that holds the point, so that the loop
theorem `bnbSearch_mem` applies.

## Inputs
* `T` – Taylor model
* `f` – enclosed function
* `ε` – tolerance
* `fuel` – step budget
* `I` – the interval the search returns
* `t` – a point of the unit box

## Hypotheses
* `h` – the model encloses the function
* `hI` – the search ends with `I`
* `ht` – the point lies in the unit box

## Conclusion
* the function's value at the point lies in the result
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The bounds on a box that holds the point hold the value. -/
private theorem Taylm.aux_reexpBounds_mem {T : Taylm 𝕋 n} {f : Vec ℝ n → ℝ} (h : T.Encloses f)
    {t : Vec ℝ n} (ht : t ∈ Real.Taylm.box n) {B : Fin n → Interval 𝕋}
    (hB : Taylm.IsInBox B t) : -- --- CONCL ---
    Taylm.IsInRange (T.step_reexpBounds B) (f t) := by -- --- PROOF ---
  unfold Taylm.step_reexpBounds
  dsimp only
  split_ifs with hc
  swap
  · exact Taylm.boundsMono_mem h ht
  -- the certified `|m| + |r| ≤ 1`
  have hmr : ∀ k, |toReal (Taylm.boxMid B k)| + |toReal (Taylm.boxRad B k)| ≤ 1 := by
    intro k
    have h1 := toReal_le_of_le ((List.all_eq_true.1 hc) k (List.mem_finRange k))
    have h2 := add_le_addUp (absolute (Taylm.boxMid B k)) (absolute (Taylm.boxRad B k))
    rw [toReal_absolute, toReal_absolute] at h2
    rw [toReal_one] at h1
    linarith
  -- the point in the coordinates of the box
  obtain ⟨s, hs, rfl⟩ := Taylm.exists_scaled_of_isInBox hB
  exact Taylm.boundsMono_mem (Taylm.reexpandMerged_outer h _ _ hmr) hs

/-- A step keeps a piece that holds the point and the value. -/
private theorem Taylm.aux_bnbAppend_has {bnd : (Fin n → Interval 𝕋) → Interval 𝕋} {t : Vec ℝ n}
    {y : ℝ} (hb : ∀ B, Taylm.IsInBox B t → Taylm.IsInRange (bnd B) y)
    {l : List ((Fin n → Interval 𝕋) × Interval 𝕋)} (hl : Taylm.HasPiece l t y) : -- --- CONCL ---
    Taylm.HasPiece (Taylm.step_bnbAppend bnd l) t y := by -- --- PROOF ---
  obtain ⟨p, hp, hpt, hy⟩ := hl
  obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hp
  simp only [Taylm.step_bnbAppend]
  generalize Taylm.argMaxIdx (l.map fun p => p.2.sup) = i
  generalize Taylm.argMaxIdx (l.map fun p => neg p.2.inf) = j
  by_cases h : a = i ∨ a = j
  · -- a halved piece
    obtain ⟨q, hq, hqt⟩ := Taylm.halveFirstWidest_has hb hpt hy
    refine ⟨q, List.mem_append_right _ (List.mem_flatMap.2 ⟨a, ?_, ?_⟩), hqt⟩
    · split_ifs with hij <;> rcases h with rfl | rfl <;> simp_all
    · simpa [List.getElem?_eq_getElem ha] using hq
  · -- a piece that stays
    push Not at h
    refine ⟨l[a], List.mem_append_left _ (List.mem_map.2 ⟨(l[a], a), ?_, rfl⟩), hpt, hy⟩
    simp [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem ha, h.1, h.2]


-- =======================================  MAIN THEOREM  ======================================= --

theorem Taylm.optBnbAdvAppend_mem {T : Taylm 𝕋 n} {f : Vec ℝ n → ℝ} (h : T.Encloses f) {ε : 𝕋}
    {fuel : ℕ} {I : Interval 𝕋} (hI : I ∈ T.optBnbAdvAppend ε fuel) {t : Vec ℝ n}
    (ht : t ∈ Real.Taylm.box n) : -- --- CONCL ---
    Taylm.IsInRange I (f t) := by -- --- PROOF ---
  -- the unit box as a float box
  have hX : Taylm.IsInBox (fun _ => ⟨neg one, one⟩ : Fin n → Interval 𝕋) t := fun k => by
    simpa only [toReal_neg, toReal_one] using abs_le.1 (ht k)
  exact Taylm.bnbSearch_mem
    (fun l hl => Taylm.aux_bnbAppend_has (fun B hB => Taylm.aux_reexpBounds_mem h ht hB) hl)
    ⟨(fun _ => ⟨neg one, one⟩, T.boundsMono), List.mem_singleton_self _, hX,
      Taylm.boundsMono_mem h ht⟩ hI

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
