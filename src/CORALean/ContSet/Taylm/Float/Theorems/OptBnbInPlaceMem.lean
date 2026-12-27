module

public import CORALean.ContSet.Taylm.Float.Operations.OptBnbInPlace
public import CORALean.ContSet.Taylm.Float.Theorems.AbsorbRoundingNominal
public import CORALean.ContSet.Taylm.Float.Theorems.BnbSearchMem
public import CORALean.ContSet.Taylm.Float.Theorems.HalveFirstWidestHas
public import CORALean.ContSet.Taylm.Float.Theorems.PolyBoundsOnMem
public import CORALean.Global.StepOf

@[expose] public section

/-!
# The branch and bound in CORA.cpp's order encloses the range

Replacing a piece by its halves keeps one that holds the point and the value, so that the loop
theorem `bnbSearch_mem` applies; the remainder takes in the rest.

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

/-- Replacing a piece by its halves keeps one that holds the point and the value. -/
private theorem Taylm.aux_replaceAt_has {bnd : (Fin n → Interval 𝕋) → Interval 𝕋} {t : Vec ℝ n}
    {y : ℝ} (hb : ∀ B, Taylm.IsInBox B t → Taylm.IsInRange (bnd B) y) (i : ℕ)
    {l : List ((Fin n → Interval 𝕋) × Interval 𝕋)} (hl : Taylm.HasPiece l t y) : -- --- CONCL ---
    Taylm.HasPiece (Taylm.step_replaceAt bnd i l) t y := by -- --- PROOF ---
  obtain ⟨p, hp, hpt, hy⟩ := hl
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
  simp only [Taylm.HasPiece, Taylm.step_replaceAt, List.mem_append]
  rcases lt_trichotomy j i with h | rfl | h
  · exact ⟨_, .inl (.inl (List.mem_take_iff_getElem.2 ⟨j, by omega, rfl⟩)), hpt, hy⟩
  · -- the halved piece
    obtain ⟨q, hq, hqt⟩ := Taylm.halveFirstWidest_has hb hpt hy
    exact ⟨q, .inl (.inr (by simpa [List.getElem?_eq_getElem hj] using hq)), hqt⟩
  · refine ⟨_, .inr (List.mem_drop_iff_getElem.2 ⟨j - (i + 1), by omega, ?_⟩), hpt, hy⟩
    congr 1
    omega


-- =======================================  MAIN THEOREM  ======================================= --

theorem Taylm.optBnbInPlace_mem {T : Taylm 𝕋 n} {f : Vec ℝ n → ℝ} (h : T.Encloses f) {ε : 𝕋}
    {fuel : ℕ} {I : Interval 𝕋} (hI : I ∈ T.optBnbInPlace ε fuel) {t : Vec ℝ n}
    (ht : t ∈ Real.Taylm.box n) : -- --- CONCL ---
    Taylm.IsInRange I (f t) := by -- --- PROOF ---
  -- the unit box as a float box
  have hX : Taylm.IsInBox (fun _ => ⟨neg one, one⟩ : Fin n → Interval 𝕋) t := fun k => by
    simpa only [toReal_neg, toReal_one] using abs_le.1 (ht k)
  have hb := fun B (hB : Taylm.IsInBox B t) => Taylm.polyBoundsOn_mem T.terms hB
  simp only [Taylm.optBnbInPlace, Option.mem_def, Option.map_eq_some_iff] at hI
  obtain ⟨b, hb', rfl⟩ := hI
  -- the search over the polynomial part
  have hs := Taylm.bnbSearch_mem (fun l hl => by
    simp only [Taylm.step_bnbInPlace]
    split_ifs
    · exact Taylm.aux_replaceAt_has hb _ hl
    all_goals exact Taylm.aux_replaceAt_has hb _ (Taylm.aux_replaceAt_has hb _ hl))
    ⟨_, List.mem_singleton_self _, hX, hb _ hX⟩ hb'
  -- the remainder with the error box
  have hr := Taylm.absorbRounding_nominal h t ht
  simp only [Taylm.nominal, Taylm.absorbRounding, Real.Taylm.poly] at hr
  have h1 := addDown_le_add b.inf (addDown T.rem.inf T.I_error.inf)
  have h2 := add_le_addUp b.sup (addUp T.rem.sup T.I_error.sup)
  simp only [Taylm.IsInRange, Taylm.absorbRounding]
  constructor <;> linarith [hs.1, hs.2, hr.1, hr.2]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
