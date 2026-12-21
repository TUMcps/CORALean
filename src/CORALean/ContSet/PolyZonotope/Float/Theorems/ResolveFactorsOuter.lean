module

public import CORALean.ContSet.PolyZonotope.Float.Operations.SubstituteFactors
public import CORALean.ContSet.PolyZonotope.Float.Operations.MergeColumns
public import CORALean.ContSet.PolyZonotope.Float.Operations.Basic
public import CORALean.ContSet.PolyZonotope.Float.Theorems.ConstructOuter
public import CORALean.ContSet.PolyZonotope.Float.Theorems.FoldConstantsOuter
public import CORALean.ContSet.PolyZonotope.Float.Theorems.CompactFactorsNominal
public import CORALean.ContSet.PolyZonotope.Float.Theorems.NonzeroIndepGensOuter
public import CORALean.ContSet.PolyZonotope.Float.Theorems.GetSubsetCoefMem
public import CORALean.ContSet.PolyZonotope.Float.Theorems.GetSubsetGClose
public import CORALean.ContSet.PolyZonotope.Float.Theorems.MemNominalSet
public import CORALean.ContSet.PolyZonotope.Real.Theorems.GetSubsetPoint

@[expose] public section

/-!
# Fixing factors, merging and compacting enclose the substituted set

The points of `pZ` at factor values `a` with those of `L` replaced by their values lie in the
result, whatever the values. `getSubset` at radius zero keeps the factor values `a` and `β` of a
point (its rounding goes into the error box), so the substitutions compose; the constructor, the
constant folding and the compaction enclose the set they are given.

## Inputs
* `pZ` – polynomial zonotope
* `L` – pairs of a factor index and its value
* `order` – order of the columns
* `a` – factor values, by index
* `β` – independent coefficients
* `e` – point of the error box
* `x` – point

## Hypotheses
* `ha` – the factor values lie in `[-1, 1]`
* `hβ` – the coefficients lie in `[-1, 1]`
* `he` – `e` lies in the error box
* `hL` – every value but the first is in `[-1, 1]`

## Conclusion
* every point of `pZ` with the factors of `L` fixed lies in the result
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Pointwise FloatOps SoundFloatArithmetic InflatedContSet

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- One `getSubset` at radius zero: the same factor values and independent factors give the point,
the rounding of the generators in the grown error box. -/
private theorem PolyZonotope.aux_getSubset_point (pZ : PolyZonotope (Vec 𝕋 n)) (k : Fin pZ.p)
    (x : 𝕋) (a : Fin pZ.p → ℝ) (β : Fin pZ.q → ℝ) (ha : ∀ i, |a i| ≤ 1) (e : Vec ℝ n)
    (he : e ∈ pZ.I_error.toSet) : -- --- CONCL ---
    ∃ e' ∈ (pZ.getSubset k x zero).I_error.toSet, ∀ i,
      toReal ((pZ.getSubset k x zero).c i)
          + (∑ l : Fin (pZ.h * (pZ.maxExp k + 1)), toReal (pZ.getSubsetGDown k x zero i l)
              * Real.PolyZonotope.monomial (Real.PolyZonotope.getSubsetE (nominal pZ) k) a l)
          + (∑ j : Fin pZ.q, toReal ((pZ.getSubset k x zero).GI j i) * β j) + e' i
        = toReal (pZ.c i) + (∑ l : Fin pZ.h, toReal (pZ.G l i)
              * Real.PolyZonotope.monomial pZ.E (Function.update a k (toReal x)) l)
          + (∑ j : Fin pZ.q, toReal (pZ.GI j i) * β j) + e i := by -- --- PROOF ---
  -- the exact and the stored generators, and the monomials of the new exponents
  set G := Real.PolyZonotope.getSubsetG (nominal pZ) k (toReal x) (toReal (zero : 𝕋)) with hG
  set Gd : Fin n → Fin (pZ.h * (pZ.maxExp k + 1)) → 𝕋 := pZ.getSubsetGDown k x zero
  set mon := Real.PolyZonotope.monomial (Real.PolyZonotope.getSubsetE (nominal pZ) k) a with hmon
  set err : Fin n → ℝ := fun i =>
    ∑ l : Fin (pZ.h * (pZ.maxExp k + 1)), (G l i - toReal (Gd i l)) * mon l with herr
  -- the rounding of the generators, scaled by the monomials, lies in the added box
  have hbox : err ∈ (PolyZonotope.generatorError (pZ.getSubsetGDiff k x zero)).toSet :=
    PolyZonotope.mem_generatorError_monomial (PolyZonotope.getSubsetG_close pZ k x zero) ha
  refine ⟨fun i => err i + e i, fun i => ?_, fun i => ?_⟩
  · have h₁ : toReal (pZ.I_error.inf i) ≤ e i := (he i).1
    have h₂ : e i ≤ toReal (pZ.I_error.sup i) := (he i).2
    have h₃ : toReal ((PolyZonotope.generatorError (pZ.getSubsetGDiff k x zero)).inf i) ≤ err i ∧
        err i ≤ toReal ((PolyZonotope.generatorError (pZ.getSubsetGDiff k x zero)).sup i) := hbox i
    refine ⟨le_trans (addDown_le_add _ _) ?_, le_trans ?_ (add_le_addUp _ _)⟩
    · simp only [Entrywise.entry]
      linarith [h₃.1]
    · simp only [Entrywise.entry]
      linarith [h₃.2]
  -- the exact generators at `a` are the original ones at `a` with factor `k` at `x`
  · have hpt := Real.PolyZonotope.getSubset_point (nominal pZ : Real.PolyZonotope (Vec ℝ n)) k
      (toReal x) (toReal (zero : 𝕋)) a
    -- coordinate `i` of the two dependent parts
    have hpti := congrFun hpt i
    simp only [Real.PolyZonotope.point, Real.PolyZonotope.getSubset, toReal_zero, zero_mul,
      add_zero, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hpti
    have hex : toReal (pZ.c i) + (∑ l : Fin (pZ.h * (pZ.maxExp k + 1)), G l i * mon l)
        + ∑ j : Fin pZ.q, toReal (pZ.GI j i) * β j
        = toReal (pZ.c i) + (∑ l : Fin pZ.h, toReal (pZ.G l i)
            * Real.PolyZonotope.monomial pZ.E (Function.update a k (toReal x)) l)
          + ∑ j : Fin pZ.q, toReal (pZ.GI j i) * β j := by
      simp only [hG, hmon, toReal_zero]
      simp only [mul_comm] at hpti ⊢
      exact congrArg (· + _) hpti
    have hsum : (∑ l : Fin (pZ.h * (pZ.maxExp k + 1)), toReal (Gd i l) * mon l) + err i
        = ∑ l : Fin (pZ.h * (pZ.maxExp k + 1)), G l i * mon l := by
      simp only [herr]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    show toReal (pZ.c i) + (∑ l : Fin (pZ.h * (pZ.maxExp k + 1)), toReal (Gd i l) * mon l)
        + (∑ j : Fin pZ.q, toReal (pZ.GI j i) * β j) + (err i + e i) = _
    linarith [hsum, hex]


/-- The substitutions compose: the point of `pZ` at the factor values with those of `L` replaced
lies in the set `substituteFactors` builds, at the same `β`. -/
private theorem PolyZonotope.aux_mem_substituteFactors (L : List (ℕ × 𝕋))
    (pZ : PolyZonotope (Vec 𝕋 n)) (a : ℕ → ℝ) (β : Fin pZ.q → ℝ) (ha : ∀ i, |a i| ≤ 1)
    (hβ : ∀ j, |β j| ≤ 1) (e : Vec ℝ n) (he : e ∈ pZ.I_error.toSet)
    (htail : ∀ kv ∈ L.tail, |toReal kv.2| ≤ 1) (x : Vec ℝ n)
    (hx : ∀ i, x i = toReal (pZ.c i) + (∑ l : Fin pZ.h, toReal (pZ.G l i)
        * Real.PolyZonotope.monomial pZ.E
          (fun k => L.foldr (fun kv v => if (k : ℕ) = kv.1 then toReal kv.2 else v) (a k)) l)
        + (∑ j : Fin pZ.q, toReal (pZ.GI j i) * β j) + e i) : -- --- CONCL ---
    x ∈ (pZ.substituteFactors L).toSet := by -- --- PROOF ---
  induction L generalizing pZ a β e x with
  | nil =>
    refine ⟨fun i => x i - e i, PolyZonotope.mem_nominalSet_iff.mpr
      ⟨fun k => a k, β, fun k => ha k, hβ, fun i => ?_⟩, e, he, funext fun i => ?_⟩
    · have := hx i
      simp only [List.foldr_nil] at this
      show x i - e i = toReal (pZ.c i) + (∑ l, toReal (pZ.G l i)
          * Real.PolyZonotope.monomial pZ.E (fun k => a k) l) + ∑ j, toReal (pZ.GI j i) * β j
      linarith
    · show x i - e i + e i = x i
      ring
  | cons kv L ih =>
    simp only [List.tail_cons] at htail
    -- the values substituted after this one, which stay in the unit box
    set a' : ℕ → ℝ := fun k => L.foldr (fun kv v => if k = kv.1 then toReal kv.2 else v) (a k)
      with ha'
    have hbound : ∀ k, |a' k| ≤ 1 := by
      intro k
      simp only [ha']
      clear ih hx ha'
      induction L with
      | nil => exact ha k
      | cons kv' L' ih' =>
        simp only [List.foldr_cons]
        split
        · exact htail _ List.mem_cons_self
        · exact ih' fun w hw => htail w (List.mem_cons_of_mem _ hw)
    have htail' : ∀ w ∈ L.tail, |toReal w.2| ≤ 1 := fun w hw => htail w (List.mem_of_mem_tail hw)
    have hfold : PolyZonotope.substituteFactors pZ (kv :: L) = PolyZonotope.substituteFactors
        (if h : kv.1 < pZ.p then pZ.getSubset ⟨kv.1, h⟩ kv.2 zero else pZ) L := rfl
    rw [hfold]
    by_cases h : kv.1 < pZ.p
    · rw [dif_pos h]
      -- the point of the step at `a'` is the point of `pZ` with this factor at its value
      obtain ⟨e', he', hpt⟩ := PolyZonotope.aux_getSubset_point pZ ⟨kv.1, h⟩ kv.2
        (fun k => a' k) β (fun k => hbound k) e he
      refine ih (pZ.getSubset ⟨kv.1, h⟩ kv.2 zero) a β ha hβ e' he' htail' x fun i => ?_
      have hupd : (fun k : Fin pZ.p => (kv :: L).foldr
            (fun kv v => if (k : ℕ) = kv.1 then toReal kv.2 else v) (a k))
          = Function.update (fun k : Fin pZ.p => a' k) ⟨kv.1, h⟩ (toReal kv.2) := by
        funext k
        simp only [List.foldr_cons, Function.update_apply, Fin.ext_iff, ha']
      rw [hx i, hupd, ← hpt i]
      rfl
    · rw [dif_neg h]
      -- an index that is no factor changes nothing
      refine ih pZ a β ha hβ e he htail' x fun i => ?_
      have hskip : (fun k : Fin pZ.p => (kv :: L).foldr
            (fun kv v => if (k : ℕ) = kv.1 then toReal kv.2 else v) (a k))
          = fun k : Fin pZ.p => a' k := by
        funext k
        have : (k : ℕ) ≠ kv.1 := fun hk => h (hk ▸ k.2)
        simp only [List.foldr_cons, if_neg this, ha']
      rw [hx i, hskip]


-- =======================================  MAIN THEOREM  ======================================= --

theorem PolyZonotope.substituteFactors_outer (pZ : PolyZonotope (Vec 𝕋 n)) (L : List (ℕ × 𝕋))
    (order : ℕ → Array (Array ℕ) → Array ℕ) (a : ℕ → ℝ) (β : Fin pZ.q → ℝ)
    (ha : ∀ i, |a i| ≤ 1) (hβ : ∀ j, |β j| ≤ 1) (e : Vec ℝ n) (he : e ∈ pZ.I_error.toSet)
    (hL : ∀ kv ∈ L.tail, |toReal kv.2| ≤ 1) (x : Vec ℝ n) : -- --- CONCL ---
    (∀ i, x i = toReal (pZ.c i) + (∑ l : Fin pZ.h, toReal (pZ.G l i)
        * Real.PolyZonotope.monomial pZ.E
          (fun k => L.foldr (fun kv v => if (k : ℕ) = kv.1 then toReal kv.2 else v) (a k)) l)
        + (∑ j : Fin pZ.q, toReal (pZ.GI j i) * β j) + e i) →
      x ∈ ((pZ.substituteFactors L).mergeColumns order).dropUnused.toSet := by -- --- PROOF ---
  intro hx
  -- the point lies in the substituted set
  have hS : x ∈ (pZ.substituteFactors L).toSet :=
    PolyZonotope.aux_mem_substituteFactors L pZ a β ha hβ e he hL x hx
  have h1 := PolyZonotope.construct_outer (pZ.substituteFactors L) order hS
  have h2 := PolyZonotope.foldConstants_outer _ h1
  have h3 : x ∈ ((pZ.substituteFactors L).mergeColumns order).compactFactors.toSet := by
    change x ∈ nominalSet _ + _
    rw [← PolyZonotope.compactFactors_nominal]
    exact h2
  exact PolyZonotope.nonzeroIndepGens_outer _ h3

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
