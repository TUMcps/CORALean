module

public import CORALean.ContSet.Zonotope.Float.Theorems.AbsorbRoundingIfAnyNominal
public import CORALean.ContSet.Zonotope.Float.Theorems.CubMapMonomialBracket
public import CORALean.ContSet.Zonotope.Float.Theorems.MemGeneratorError
public import CORALean.ContSet.Zonotope.Real.Theorems.CubMapCoeff

@[expose] public section

/-!
# `Zonotope.cubMap` over-approximates the cubic map, over a floating-point scalar

Every point of the operand, box included, is a point of the nominal set of `absorbRoundingIfAny`.
Its cubic image has the coefficients of `Real.Zonotope.cubMap_coeff` over all ordered triples; the
generators off the kept monomials are zero, so the sum runs over the kept ones. The stored center
and generators are off by at most the gaps in the box (`cubMapMonomial_bracket`). Outer only: the
monomials `β_x β_y β_w` of the factors are tied to each other, and a zonotope frees them.

## Inputs
* `T` – cubic tensor
* `Z` – zonotope

## Hypotheses
* none

## Conclusion
* cubic image is contained in the computed zonotope
-/

-- Authors:       Claude Opus 5.5, Claude Opus 5.6
-- Written:       12-October-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix FloatOps SoundFloatArithmetic InflatedContSet

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A sum over all triples that is `0` off the kept ones, over the kept ones. -/
private theorem Zonotope.aux_sum_kept (N : ℕ) (f : Fin ((N + 1) * (N + 1) * (N + 1)) → ℝ)
    (hf : ∀ l, let t := Real.Zonotope.cubIdx (N + 1) (N + 1) (N + 1) l
      ¬(t.1.1 ≤ t.1.2 ∧ t.1.2 ≤ t.2 ∧ ¬(t.1.1 = 0 ∧ t.1.2 = 0 ∧ t.2 = 0)) →
        f l = 0) : -- --- CONCL ---
    ∑ l, f l = ∑ l : Fin (Zonotope.step_cubMapKept N).size,
      f (Zonotope.step_cubMapKept N)[l] := by -- --- PROOF ---
  -- the kept triples as a list without repetitions
  have h : ∑ l : Fin (Zonotope.step_cubMapKept N).toList.length,
        f (Zonotope.step_cubMapKept N).toList[l.1]
      = ((Zonotope.step_cubMapKept N).toList.map f).sum :=
    Fin.sum_univ_fun_getElem _ _
  refine Eq.trans ?_ h.symm
  rw [Zonotope.step_cubMapKept, List.toList_toArray]
  rw [← List.sum_toFinset _ ((List.nodup_finRange _).filter _), List.toFinset_filter,
    List.toFinset_finRange]
  refine (Finset.sum_filter_of_ne fun l _ hl => ?_).symm
  by_contra hc
  exact hl (hf l fun ht => hc (decide_eq_true ht))

/-- The stored center of output `i`, both roundings. -/
private def Zonotope.aux_center (T : Fin m → Fin n → Mat 𝕋 n n) (Y : Zonotope (Vec 𝕋 n))
    (i : Fin m) : 𝕋 × 𝕋 :=
  Zonotope.step_cubMapCenter (Zonotope.step_cubMapListQuad (T i) (Fin.cons Y.c Y.G))

/-- The stored generator of the triple `l`, both roundings. -/
private def Zonotope.aux_gen (T : Fin m → Fin n → Mat 𝕋 n n) (Y : Zonotope (Vec 𝕋 n))
    (l : Fin ((Y.h + 1) * (Y.h + 1) * (Y.h + 1))) (i : Fin m) : 𝕋 × 𝕋 :=
  Zonotope.step_cubMapGen (Zonotope.step_cubMapListQuad (T i) (Fin.cons Y.c Y.G)) l

omit [SoundFloatArithmetic 𝕋] in
/-- The stored tables hold what they tabulate. -/
private theorem Zonotope.aux_core_eq (T : Fin m → Fin n → Mat 𝕋 n n)
    (Y : Zonotope (Vec 𝕋 n)) : -- --- CONCL ---
    Zonotope.step_cubMapCore T Y =
      { h := (Zonotope.step_cubMapKept Y.h).size
        c := fun i => (Zonotope.aux_center T Y i).1
        G := fun l i => (Zonotope.aux_gen T Y (Zonotope.step_cubMapKept Y.h)[l] i).1
        I_error := (Interval.residual (fun i => (Zonotope.aux_center T Y i).1)
            (fun i => (Zonotope.aux_center T Y i).2)
            (fun i => (Zonotope.aux_center T Y i).1)).plus
          (Zonotope.generatorError fun i (l : Fin (Zonotope.step_cubMapKept Y.h).size) =>
            subUp (Zonotope.aux_gen T Y (Zonotope.step_cubMapKept Y.h)[l] i).2
              (Zonotope.aux_gen T Y (Zonotope.step_cubMapKept Y.h)[l] i).1) } := by -- --- PROOF ---
  simp only [Zonotope.step_cubMapCore, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta,
    Interval.materialise_eq]
  rfl

/-- The exact center is between the two roundings of the stored one. -/
private theorem Zonotope.aux_center_between (T : Fin m → Fin n → Mat 𝕋 n n)
    (Y : Zonotope (Vec 𝕋 n)) (i : Fin m) : -- --- CONCL ---
    let r := (Real.Zonotope.cubMap (fun i k => toRealMat (T i k))
      (nominal Y : Real.Zonotope (Vec ℝ n))).c i
    toReal (Zonotope.aux_center T Y i).1 ≤ r
      ∧ r ≤ toReal (Zonotope.aux_center T Y i).2 := by -- --- PROOF ---
  intro r
  have hB := Zonotope.cubMapMonomial_bracket T Y i
  have e : r = Real.Zonotope.cubFold (fun i k => toRealMat (T i k))
        (nominal Y : Real.Zonotope (Vec ℝ n)) i 0 0 0
      + ∑ y : Fin Y.h, Real.Zonotope.cubFold (fun i k => toRealMat (T i k))
        (nominal Y : Real.Zonotope (Vec ℝ n)) i 0 y.succ y.succ / 2 := by
    rw [← Finset.sum_div, div_eq_inv_mul, ← one_div]; rfl
  rw [e]
  -- the constant monomial, and the sum of the halved squares
  refine ⟨le_trans (addDown_le_add _ _) (add_le_add (hB 0 0 0).1
      (le_trans (sumDown_le_sum _) (Finset.sum_le_sum fun y _ => ?_))),
    le_trans (add_le_add (hB 0 0 0).2
      (le_trans (Finset.sum_le_sum fun y _ => ?_) (sum_le_sumUp _))) (add_le_addUp _ _)⟩
  · rw [toReal_half]; linarith [(hB 0 y.succ y.succ).1]
  · rw [toReal_half]; linarith [(hB 0 y.succ y.succ).2]

/-- The stored generator of a kept triple is off the exact one by at most its gap. -/
private theorem Zonotope.aux_gen_close (T : Fin m → Fin n → Mat 𝕋 n n) (Y : Zonotope (Vec 𝕋 n))
    (i : Fin m) (l : Fin (Zonotope.step_cubMapKept Y.h).size) : -- --- CONCL ---
    let k := (Zonotope.step_cubMapKept Y.h)[l]
    |(Real.Zonotope.cubMap (fun i k => toRealMat (T i k))
          (nominal Y : Real.Zonotope (Vec ℝ n))).G k i - toReal (Zonotope.aux_gen T Y k i).1|
      ≤ toReal (subUp (Zonotope.aux_gen T Y k i).2
        (Zonotope.aux_gen T Y k i).1) := by -- --- PROOF ---
  intro k
  have hl : k ∈ Zonotope.step_cubMapKept Y.h := Array.getElem_mem _
  have ht := (List.mem_filter.mp (List.mem_toArray.mp hl)).2
  simp only [decide_eq_true_eq] at ht
  refine le_trans ?_ (sub_le_subUp _ _)
  have e : (Real.Zonotope.cubMap (fun i k => toRealMat (T i k))
    (nominal Y : Real.Zonotope (Vec ℝ n))).G k i = _ := if_pos ht
  rw [e]
  -- the coefficient, halved for a square
  simp only [Zonotope.aux_gen, Zonotope.step_cubMapGen]
  generalize Real.Zonotope.cubIdx (Y.h + 1) (Y.h + 1) (Y.h + 1) k = t
  have hb := Zonotope.cubMapMonomial_bracket T Y i t.1.1 t.1.2 t.2
  split_ifs
  · simp only [toReal_half]
    rw [abs_of_nonneg] <;> linarith [hb.1, hb.2]
  · rw [abs_of_nonneg] <;> linarith [hb.1, hb.2]

/-- The exact image as the stored center and generators at `γ`, and what they miss. -/
private theorem Zonotope.aux_split (T : Fin m → Fin n → Mat 𝕋 n n) (Y : Zonotope (Vec 𝕋 n))
    (γ : Fin ((Y.h + 1) * (Y.h + 1) * (Y.h + 1)) → ℝ) (i : Fin m) : -- --- CONCL ---
    let cm := Real.Zonotope.cubMap (fun i k => toRealMat (T i k))
      (nominal Y : Real.Zonotope (Vec ℝ n))
    let kept := Zonotope.step_cubMapKept Y.h
    cm.c i + ∑ l, γ l * cm.G l i
      = toReal (Zonotope.aux_center T Y i).1
        + ∑ l : Fin kept.size, toReal (Zonotope.aux_gen T Y kept[l] i).1 * γ kept[l]
        + (cm.c i - toReal (Zonotope.aux_center T Y i).1
          + ∑ l : Fin kept.size,
            (cm.G kept[l] i - toReal (Zonotope.aux_gen T Y kept[l] i).1)
              * γ kept[l]) := by -- --- PROOF ---
  intro cm kept
  -- the triples left out add nothing
  have hk := Zonotope.aux_sum_kept Y.h (fun l => γ l * cm.G l i) fun l hl =>
    have e : cm.G l i = 0 := if_neg hl
    mul_eq_zero_of_right _ e
  refine (congrArg (cm.c i + ·) hk).trans ?_
  have hsplit : ∑ l : Fin kept.size, γ kept[l] * cm.G kept[l] i
      = ∑ l : Fin kept.size, toReal (Zonotope.aux_gen T Y kept[l] i).1 * γ kept[l]
        + ∑ l : Fin kept.size,
          (cm.G kept[l] i - toReal (Zonotope.aux_gen T Y kept[l] i).1) * γ kept[l] := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  refine (congrArg (cm.c i + ·) hsplit).trans ?_
  ring


-- =======================================  MAIN THEOREM  ======================================= --

theorem Zonotope.cubMap_outer (T : Fin m → Fin n → Mat 𝕋 n n)
    (Z : Zonotope (Vec 𝕋 n)) : -- --- CONCL ---
    Real.PolyZonotope.cubEval (fun i k => toRealMat (T i k)) '' Z.toSet
      ⊆ (Z.cubMap T).toSet := by -- --- PROOF ---
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨p, hp, hxp⟩ := Zonotope.mem_nominalSet_iff.mp
    (Zonotope.absorbRoundingIfAny_nominal Z hx)
  unfold Zonotope.cubMap
  generalize Z.absorbRoundingIfAny = Y at p hp hxp ⊢
  -- the coefficients of the exact cubic map of the operand
  obtain ⟨γ, hγ, -, hq⟩ := Real.Zonotope.cubMap_coeff (fun i k => toRealMat (T i k))
    (nominal Y : Real.Zonotope (Vec ℝ n)) p hp
  have hx' : x = toRealVec Y.c + ∑ j, p j • toRealVec (Y.G j) := by
    funext i
    simp [hxp i, Finset.sum_apply, mul_comm, toRealVec]
  -- the image at the coefficients of the kept monomials, the gaps in the box
  rw [Zonotope.aux_core_eq]
  refine ⟨_, Zonotope.mem_nominalSet_iff.mpr
      ⟨fun l => γ (Zonotope.step_cubMapKept Y.h)[l], fun l => hγ _, fun _ => rfl⟩, _,
    Interval.plus_outer _ _ ⟨_, Interval.sub_mem_residual (Zonotope.aux_center_between T Y), _,
      Zonotope.mem_generatorError (Zonotope.aux_gen_close T Y)
        (fun l => hγ (Zonotope.step_cubMapKept Y.h)[l]), rfl⟩, ?_⟩
  funext i
  have e := congrFun hq i
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e
  rw [hx']
  exact ((e.trans (Zonotope.aux_split T Y γ i))).symm

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
