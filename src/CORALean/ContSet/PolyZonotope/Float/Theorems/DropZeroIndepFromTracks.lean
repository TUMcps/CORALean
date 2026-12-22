module

public import CORALean.ContSet.PolyZonotope.Float.Definitions.Tracks
public import CORALean.ContSet.PolyZonotope.Float.Operations.DropZeroIndepFrom

@[expose] public section

/-!
# Dropping the zero independent generators behind the first ones keeps a tracking

The kept indices are distinct, begin with the indices of `X`'s independent generators and leave out
only certified zeros. So the values of the kept generators give the same point, and the first of
them are still those of `X`.

## Inputs
* `X` – polynomial zonotope
* `Y` – image of the polynomial zonotope
* `f` – map

## Hypotheses
* `h` – the image tracks the map over the polynomial zonotope

## Conclusion
* the image without its zero independent generators past those of `X` still tracks the map
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- What the later indices are: from `s` on, without repetition, and all that are not zero. -/
private theorem PolyZonotope.aux_laterIndep (s : ℕ) (pZ : PolyZonotope (Vec 𝕋 n)) : -- --- CONCL ---
    (∀ j ∈ pZ.step_laterIndep s, s ≤ j.val) ∧ (pZ.step_laterIndep s).toList.Nodup ∧
      ∀ j : Fin pZ.q, s ≤ j.val → j ∉ pZ.step_laterIndep s →
        ∀ i, toReal (pZ.GI j i) = 0 := by -- --- PROOF ---
  refine ⟨fun j hj => ?_, ?_, fun j hs hj i => ?_⟩
  · simp only [PolyZonotope.step_laterIndep, Array.mem_filter, Bool.and_eq_true,
      Nat.ble_eq] at hj
    exact hj.2.1
  · simp only [PolyZonotope.step_laterIndep, Array.toList_filter, Array.toList_ofFn, List.ofFn_id]
    exact (List.nodup_finRange _).filter _
  · -- an index left out is certified zero in every coordinate
    have hall : ((List.finRange n).all fun i => le (pZ.GI j i) zero && le zero (pZ.GI j i)) = true
        := by
      by_contra hne
      refine hj ?_
      simp only [PolyZonotope.step_laterIndep, Array.mem_filter, Array.mem_ofFn, id_eq,
        exists_eq, true_and, Bool.and_eq_true, Nat.ble_eq]
      exact ⟨hs, by simpa using hne⟩
    have h := List.all_eq_true.mp hall i (List.mem_finRange i)
    rw [Bool.and_eq_true] at h
    have h1 := toReal_le_of_le h.1
    have h2 := toReal_le_of_le h.2
    rw [toReal_zero] at h1 h2
    exact le_antisymm h1 h2

/-- The kept places are distinct generators, and one left out is zero. -/
private theorem PolyZonotope.aux_keptIndep (s : ℕ) (pZ : PolyZonotope (Vec 𝕋 n)) : -- --- CONCL ---
    Function.Injective (pZ.step_keptIndep s (pZ.step_laterIndep s)) ∧
      ∀ j ∉ Set.range (pZ.step_keptIndep s (pZ.step_laterIndep s)),
        ∀ i, toReal (pZ.GI j i) = 0 := by -- --- PROOF ---
  obtain ⟨hge, hnd, hz⟩ := pZ.aux_laterIndep s
  set ks := pZ.step_laterIndep s
  constructor
  -- a later index is at least `s`, an index of the first ones below it
  · intro a b
    refine Fin.addCases (fun a => ?_) (fun a => ?_) a <;>
      refine Fin.addCases (fun b => ?_) (fun b => ?_) b <;>
        simp only [PolyZonotope.step_keptIndep, Fin.addCases_left, Fin.addCases_right] <;> intro hab
    · rw [Fin.castLE_injective _ hab]
    · have h1 := hge _ (Array.getElem_mem b.isLt)
      have h2 := congrArg Fin.val hab
      have h3 := a.isLt
      simp only [Fin.val_castLE] at h2
      omega
    · have h1 := hge _ (Array.getElem_mem a.isLt)
      have h2 := congrArg Fin.val hab
      have h3 := b.isLt
      simp only [Fin.val_castLE] at h2
      omega
    -- two later places are distinct indices
    · have h := (List.Nodup.getElem_inj_iff hnd (i := a.val) (j := b.val)
        (hi := by simp) (hj := by simp)).mp (by simpa using hab)
      rw [Fin.ext h]
  · intro j hj
    refine hz j ?_ fun hmem => hj ?_
    · -- an index below `s` is kept
      by_contra hlt
      exact hj ⟨Fin.castAdd _ ⟨j.val, by omega⟩, by
        unfold PolyZonotope.step_keptIndep
        rw [Fin.addCases_left]
        rfl⟩
    · obtain ⟨t, ht, hjt⟩ := Array.getElem_of_mem hmem
      exact ⟨Fin.natAdd _ ⟨t, ht⟩, by
        unfold PolyZonotope.step_keptIndep
        rw [Fin.addCases_right]
        exact hjt⟩


-- =======================================  MAIN THEOREM  ======================================= --

theorem PolyZonotope.Tracks.dropZeroIndepFrom {X : PolyZonotope (Vec 𝕋 n)}
    {Y : PolyZonotope (Vec 𝕋 m)} {f : Vec ℝ n → Vec ℝ m} (h : X.Tracks Y f) : -- --- CONCL ---
    X.Tracks (Y.dropZeroIndepFrom X.q) f := by -- --- PROOF ---
  obtain ⟨hh, hq, H⟩ := h
  obtain ⟨hinj, hz⟩ := Y.aux_keptIndep X.q
  set e := Y.step_keptIndep X.q (Y.step_laterIndep X.q)
  have hle : X.q ≤ min X.q Y.q + (Y.step_laterIndep X.q).size := by omega
  refine ⟨hh, hle, fun a β x ha hx => ?_⟩
  obtain ⟨a', γ, ha', hE, hγ, hγ1, eY, heY, hxy⟩ := H a β x ha hx
  refine ⟨a', fun k => γ (e k), ha', hE, fun j => ?_, fun k => hγ1 (e k), eY, heY, fun i => ?_⟩
  · -- the first places are the first generators
    have hj : e (Fin.castLE hle j) = Fin.castLE hq j := by
      have : Fin.castLE hle j = Fin.castAdd _ (⟨j.val, by omega⟩ : Fin (min X.q Y.q)) := rfl
      rw [this]
      simp only [e, PolyZonotope.step_keptIndep, Fin.addCases_left]
      rfl
    exact (congrArg γ hj).trans (hγ j)
  · -- the generators left out are zero, so the sums agree
    have hsum : ∑ k, toReal (Y.GI (e k) i) * γ (e k) = ∑ j, toReal (Y.GI j i) * γ j :=
      Fintype.sum_of_injective e hinj _ _ (fun j hj => by rw [hz j hj i, zero_mul]) fun _ => rfl
    rw [hxy i, ← hsum]
    rfl

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
