module

public import CORALean.ContSet.Taylm.Float.Operations.OptBernsteinTensor
public import CORALean.ContSet.Taylm.Float.Theorems.AbsorbRoundingNominal
public import CORALean.ContSet.Taylm.Float.Theorems.BernsteinEntryBoundsMem
public import CORALean.ContSet.Taylm.Float.Theorems.LeListMax
public import CORALean.ContSet.Taylm.Float.Theorems.ListMinLe
public import CORALean.ContSet.Taylm.Float.Theorems.MemBernsteinIdx
public import CORALean.ContSet.Taylm.Float.Theorems.RangeMulMem
public import CORALean.ContSet.Taylm.Float.Theorems.SumRangesMem
public import CORALean.ContSet.Taylm.Real.Theorems.OptBernsteinMem
public import CORALean.Global.StepOf

@[expose] public section

/-!
# The Bernstein bounds by the tensor enclose the range

After the axes `S` the entry `β` is the sum over the terms of the coefficient times one factor per
variable: the entry of the map on an axis of `S`, and on the others 1 where the exponent is `β`'s
and 0 elsewhere (`aux_axis`). After all axes these are the Bernstein coefficients, whose least and
greatest bound the polynomial (`Real.Taylm.optBernstein_mem`).

## Inputs
* `T` – Taylor model
* `f` – enclosed function
* `t` – a point of the unit box

## Hypotheses
* `h` – the model encloses the function
* `ht` – the point lies in the unit box

## Conclusion
* the function's value at the point lies in the bounds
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

/-- The entry `β` of the tensor after the axes `S`, exactly. -/
private noncomputable def Taylm.aux_entry (L : List (𝕋 × (Fin n → ℕ))) (N : ℕ) (S : List (Fin n))
    (β : Fin n → Fin (N + 1)) : ℝ :=
  (L.map fun a => toReal a.1 * ∏ k, if k ∈ S then Real.Taylm.bernsteinEntry N (a.2 k) (β k)
    else if a.2 k = (β k).val then 1 else 0).sum

/-- One more axis: the map's row picks the exponent of each term. -/
private theorem Taylm.aux_axis {L : List (𝕋 × (Fin n → ℕ))} {N : ℕ} (hN : ∀ a ∈ L, ∀ k, a.2 k ≤ N)
    {S : List (Fin n)} {k : Fin n} (hk : k ∉ S) (β : Fin n → Fin (N + 1)) : -- --- CONCL ---
    ((List.finRange (N + 1)).map fun l : Fin (N + 1) => Real.Taylm.bernsteinEntry N l (β k)
      * Taylm.aux_entry L N S (Function.update β k l)).sum = Taylm.aux_entry L N (S ++ [k]) β
    := by -- --- PROOF ---
  induction L with
  | nil => simp [Taylm.aux_entry]
  | cons a L ih =>
    have ih := ih fun b hb => hN b (List.mem_cons_of_mem a hb)
    simp only [Taylm.aux_entry, List.map_cons, List.sum_cons, mul_add, List.sum_map_add] at ih ⊢
    rw [ih]
    congr 1
    -- the term `a`: the factors of the other variables do not see the axis
    have hsplit : ∀ l : Fin (N + 1), (∏ i, if i ∈ S then
          Real.Taylm.bernsteinEntry N (a.2 i) (Function.update β k l i)
          else if a.2 i = (Function.update β k l i).val then 1 else 0)
        = (if a.2 k = l.val then 1 else 0) * ∏ i ∈ Finset.univ.erase k, if i ∈ S then
          Real.Taylm.bernsteinEntry N (a.2 i) (β i) else if a.2 i = (β i).val then 1 else 0 := by
      intro l
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      simp only [hk, if_false, Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun i hi => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    -- with the axis in the list, its factor is the map's entry
    have hprod : (∏ i, if i ∈ S ++ [k] then Real.Taylm.bernsteinEntry N (a.2 i) (β i)
          else if a.2 i = (β i).val then 1 else 0)
        = Real.Taylm.bernsteinEntry N (a.2 k) (β k) * ∏ i ∈ Finset.univ.erase k, if i ∈ S then
          Real.Taylm.bernsteinEntry N (a.2 i) (β i) else if a.2 i = (β i).val then 1 else 0 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      congr 1
      · simp
      · exact Finset.prod_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
    simp only [hsplit, hprod]
    rw [← Fin.sum_univ_def, Finset.sum_eq_single
      (⟨a.2 k, Nat.lt_succ_of_le (hN a List.mem_cons_self k)⟩ : Fin (N + 1))]
    · simp only [if_true]
      ring
    · intro l _ hl
      rw [if_neg fun h => hl (Fin.ext h.symm)]
      ring
    · exact fun h => absurd (Finset.mem_univ _) h

/-- An entry of a stored tensor is the tensor's. -/
private theorem Taylm.aux_store {m : ℕ} {α : Type} (A : (Fin n → Fin m) → α) (β : Fin n → Fin m) :
    Taylm.step_tensorEntry (Taylm.step_tensorStore A) β = A β := by
  simp only [Taylm.step_tensorEntry, Taylm.step_tensorStore, Vector.get, Fin.val_cast,
    Vector.toArray_ofFn, Array.getElem_ofFn]
  exact congrArg A (finFunctionFinEquiv.symm_apply_apply β)

/-- The tensor after a list of axes encloses the exact one. -/
private theorem Taylm.aux_foldl_mem {L : List (𝕋 × (Fin n → ℕ))} {N : ℕ}
    (hN : ∀ a ∈ L, ∀ k, a.2 k ≤ N) {M : Fin (N + 1) → Fin (N + 1) → Interval 𝕋}
    (hM : ∀ j l, Taylm.IsInRange (M j l) (Real.Taylm.bernsteinEntry N l j)) (l : List (Fin n))
    {S : List (Fin n)} (hS : (S ++ l).Nodup) {A : Vector (Interval 𝕋) ((N + 1) ^ n)}
    (hA : ∀ β, Taylm.IsInRange (Taylm.step_tensorEntry A β)
      (Taylm.aux_entry L N S β)) : -- --- CONCL ---
    ∀ β, Taylm.IsInRange (Taylm.step_tensorEntry (l.foldl (fun A k =>
      Taylm.step_tensorAxis M k A) A) β) (Taylm.aux_entry L N (S ++ l) β)
    := by -- --- PROOF ---
  induction l generalizing S A with
  | nil => simpa using hA
  | cons k l ih =>
    have hk : k ∉ S := fun h =>
      (List.nodup_append.1 hS).2.2 k h k List.mem_cons_self rfl
    rw [List.append_cons]
    refine ih (by simpa using hS) fun β => ?_
    show Taylm.IsInRange (Taylm.step_tensorEntry (Taylm.step_tensorStore fun β =>
      Taylm.sumRanges (fun l => Taylm.rangeMul (M (β k) l)
        (Taylm.step_tensorEntry A (Function.update β k l))) ⟨zero, zero⟩
          (List.finRange (N + 1))) β) _
    rw [Taylm.aux_store, ← Taylm.aux_axis hN hk β]
    -- the sum along the axis, from zero
    have := Taylm.sumRanges_mem
      (fun l => Taylm.rangeMul (M (β k) l) (Taylm.step_tensorEntry A (Function.update β k l)))
      (List.finRange (N + 1))
      (fun l : Fin (N + 1) => Real.Taylm.bernsteinEntry N l (β k)
        * Taylm.aux_entry L N S (Function.update β k l))
      (I := ⟨zero, zero⟩) (x := 0) (by simp [toReal_zero])
      fun l _ => Taylm.rangeMul_mem (hM (β k) l) (hA _)
    rwa [zero_add] at this

/-- The tensor of the coefficients: the terms whose exponents are the index. -/
private theorem Taylm.aux_coef_mem (L : List (𝕋 × (Fin n → ℕ))) (N : ℕ)
    (β : Fin n → Fin (N + 1)) : -- --- CONCL ---
    Taylm.IsInRange (Taylm.step_tensorCoef L β) (Taylm.aux_entry L N [] β) := by -- --- PROOF ---
  have e : Taylm.aux_entry L N [] β
      = (((L.filter fun a => ∀ k, a.2 k = (β k).val).map Prod.fst).map toReal).sum := by
    induction L with
    | nil => rfl
    | cons a L ih =>
      simp only [Taylm.aux_entry, List.map_cons, List.sum_cons, List.not_mem_nil, if_false,
        List.filter_cons] at ih ⊢
      rw [ih]
      by_cases h : ∀ k, a.2 k = (β k).val
      · simp [h]
      · obtain ⟨k, hk⟩ := not_forall.1 h
        rw [Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)]
        simp [h]
  rw [e]
  exact ⟨listSumDown_le _, sum_le_listSumUp _⟩


-- =======================================  MAIN THEOREM  ======================================= --

theorem Taylm.optBernsteinTensor_mem {T : Taylm 𝕋 n} {f : Vec ℝ n → ℝ} (h : T.Encloses f)
    {t : Vec ℝ n} (ht : t ∈ Real.Taylm.box n) : -- --- CONCL ---
    Taylm.IsInRange T.optBernsteinTensor (f t) := by -- --- PROOF ---
  -- the exact bound, and the exact degree the float degree reads as
  have hr := Real.Taylm.optBernstein_mem h ht
  have hN : T.nominal.bernsteinDegree
      = (T.terms.map fun a => Finset.univ.sup a.2).foldr max 0 := by
    simp [Real.Taylm.bernsteinDegree, Taylm.nominal, List.map_map, Function.comp_def]
  unfold Taylm.optBernsteinTensor
  have hle : ∀ a ∈ T.terms, ∀ k, a.2 k ≤ (T.terms.map fun a => Finset.univ.sup a.2).foldr max 0 :=
    fun a ha k => (Finset.le_sup (f := a.2) (Finset.mem_univ k)).trans
      (List.le_max_of_le (List.mem_map.2 ⟨a, ha, rfl⟩) le_rfl)
  generalize (T.terms.map fun a => Finset.univ.sup a.2).foldr max 0 = N at hN hle ⊢
  subst hN
  -- the tensor after all axes
  have hA := Taylm.aux_foldl_mem hle (M := fun j l => ((Vector.ofFn fun j : Fin
      (T.nominal.bernsteinDegree + 1) => Vector.ofFn fun l : Fin (T.nominal.bernsteinDegree + 1) =>
      Taylm.bernsteinEntryBounds (𝕋 := 𝕋) T.nominal.bernsteinDegree l j).get j).get l)
    (fun j l => by
      have := Taylm.bernsteinEntryBounds_mem (𝕋 := 𝕋) T.nominal.bernsteinDegree l j
        (Nat.lt_succ_iff.1 j.2)
      simpa [Vector.get, Taylm.IsInRange] using this)
    (List.finRange n) (S := []) (by simpa using List.nodup_finRange n)
    (A := Taylm.step_tensorStore (Taylm.step_tensorCoef T.terms))
    (fun β => by rw [Taylm.aux_store]; exact Taylm.aux_coef_mem T.terms _ β)
  -- its entries are the Bernstein coefficients
  have hE : ∀ β, Taylm.aux_entry T.terms T.nominal.bernsteinDegree ([] ++ List.finRange n) β
      = Real.Taylm.bernsteinCoeff T.nominal.terms T.nominal.bernsteinDegree β := fun β => by
    simp [Taylm.aux_entry, Real.Taylm.bernsteinCoeff, Taylm.nominal, List.map_map,
      Function.comp_def]
  simp only [hE] at hA
  simp only [Real.Taylm.optBernstein] at hr
  constructor
  · refine le_trans (addDown_le_add _ _) (le_trans ?_ hr.1)
    exact add_le_add (Finset.le_inf' _ _ fun β _ =>
      (Taylm.listMin_le _ (Taylm.mem_bernsteinIdx n _ β)).trans (hA β).1) (addDown_le_add _ _)
  · refine le_trans hr.2 (le_trans ?_ (add_le_addUp _ _))
    exact add_le_add (Finset.sup'_le _ _ fun β _ => (hA β).2.trans
      (Taylm.le_listMax (fun β => (_ : Interval 𝕋).sup) (Taylm.mem_bernsteinIdx n _ β)))
      (add_le_addUp _ _)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
