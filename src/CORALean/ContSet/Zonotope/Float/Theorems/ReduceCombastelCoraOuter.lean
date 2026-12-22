module

public import CORALean.ContSet.Zonotope.Float.Operations.ReduceCombastelCora
public import CORALean.ContSet.Zonotope.Float.Theorems.MemNominalSet
public import CORALean.ContSet.Zonotope.Real.Theorems.AbsCoefficientLeOne
public import CORALean.ContSet.Zonotope.Real.Theorems.MulCoefficient
public import CORALean.ContSet.Zonotope.Real.Theorems.SumDiagonalMul
public import CORALean.Global.Float.SoundFloatArithmetic

@[expose] public section

/-!
# `Zonotope.reduceCombastelCora` encloses the zonotope

The zero generators contribute nothing, and the picked generators lie in the axis box of their
absolute row sums, rounded up: which generators the float lengths pick does not matter.

## Inputs
* `p` – the precision of the square root
* `Z` – zonotope
* `o` – target order

## Hypotheses
* none

## Conclusion
* the reduced zonotope contains `Z`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Zonotope.reduceCombastelCora_outer (p : ℕ) (Z : Zonotope (Vec 𝕋 n))
    (o : ℕ) : -- --- CONCL ---
    Z.toSet ⊆ (Z.reduceCombastelCora p o).toSet := by -- --- PROOF ---
  rintro _ ⟨z, hz, e, he, rfl⟩
  obtain ⟨a, ha, hz⟩ := Zonotope.mem_nominalSet_iff.mp hz
  unfold Zonotope.reduceCombastelCora
  dsimp only
  -- at or below the order nothing changes
  split_ifs with hle
  · exact ⟨z, Zonotope.mem_nominalSet_iff.mpr ⟨a, ha, hz⟩, e, he, rfl⟩
  set js := Z.step_nonzeroCora with hjs
  set picked := Z.step_shortestCora p js (js.length - n * (o - 1)) with hpicked
  set kept := js.filter fun j => !picked.contains j with hkept
  -- the picked generators are some of the nonzero ones, each once
  have hjsn : js.Nodup := (List.nodup_finRange _).filter _
  have hsub : picked.Subperm js :=
    (List.take_sublist _ _).subperm.trans (List.mergeSort_perm _ _).subperm
  have hpn : picked.Nodup :=
    ((List.mergeSort_perm _ _).nodup_iff.mpr hjsn).sublist (List.take_sublist _ _)
  -- the sum of all generators: the kept ones and the picked ones, the zero ones adding nothing
  have hsplit : ∀ i, ∑ j, toReal (Z.G j i) * a j
      = (∑ l : Fin kept.length, toReal (Z.G kept[l] i) * a kept[l])
        + ∑ l : Fin picked.length, toReal (Z.G picked[l] i) * a picked[l] := by
    intro i
    -- a generator outside `js` is zero
    set f : Fin Z.h → ℝ := fun j => toReal (Z.G j i) * a j with hf
    have hzero : ∀ j, j ∉ js.toFinset → f j = 0 := by
      intro j hj
      have h : ∀ k, (le (Z.G j k) FloatOps.zero && le FloatOps.zero (Z.G j k)) = true := by
        intro k
        by_contra hk
        refine hj (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_finRange j, ?_⟩))
        refine List.any_eq_true.mpr ⟨k, List.mem_finRange k, ?_⟩
        rw [Bool.not_eq_true']
        simpa using hk
      have hk := h i
      rw [Bool.and_eq_true] at hk
      have h1 := toReal_le_of_le hk.1
      have h2 := toReal_le_of_le hk.2
      rw [toReal_zero] at h1 h2
      simp [hf, le_antisymm h1 h2]
    -- the nonzero ones split into the kept and the picked
    have hps : picked.toFinset ⊆ js.toFinset := fun j hj =>
      List.mem_toFinset.mpr (hsub.subset (List.mem_toFinset.mp hj))
    have hk : kept.toFinset = js.toFinset \ picked.toFinset := by
      ext j
      simp [hkept]
    have hkn : kept.Nodup := hjsn.filter _
    rw [← Finset.sum_subset (Finset.subset_univ js.toFinset) fun j _ hj => hzero j hj,
      ← Finset.sum_sdiff hps, ← hk, List.sum_toFinset f hkn, List.sum_toFinset f hpn]
    exact congrArg₂ (· + ·) (Fin.sum_univ_fun_getElem kept f).symm
      (Fin.sum_univ_fun_getElem picked f).symm
  -- the picked part lies in the box of its row sums
  set r : Vec 𝕋 n := Z.step_boxCora picked with hr
  set s : Vec ℝ n := fun i => ∑ l : Fin picked.length, toReal (Z.G picked[l] i) * a picked[l]
    with hs
  have hbox : ∀ i, |s i| ≤ toReal (r i) := by
    intro i
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans (Finset.sum_le_sum fun l _ => ?_)
      (sum_le_sumUp _))
    rw [abs_mul, toReal_absolute]
    exact mul_le_of_le_one_right (abs_nonneg _) (ha _)
  -- the factors: the kept ones, then one per axis of the box
  set β : Fin n → ℝ := fun i => Real.Zonotope.coefficient (toReal (r i)) (s i) with hβ
  refine ⟨z, Zonotope.mem_nominalSet_iff.mpr
    ⟨Fin.append (fun l => a kept[l]) β, fun j => ?_, fun i => ?_⟩, e, he, rfl⟩
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · rw [Fin.append_left]; exact ha _
    · rw [Fin.append_right]
      exact Real.Zonotope.abs_coefficient_le_one (le_trans (abs_nonneg _) (hbox l)) (hbox l)
  -- the point: the box's columns reproduce the picked part
  · show z i = toReal (Z.c i) + ∑ j : Fin (kept.length + n),
      toReal (Fin.append (fun l => Z.G kept[l]) (diagonalBlock r) j i)
        * Fin.append (fun l => a kept[l]) β j
    have hd : ∑ l, toReal (diagonalBlock r l i) * β l = s i := by
      have h : ∀ l, toReal (diagonalBlock r l i) * β l
          = Matrix.diagonal (toRealVec r) i l * β l := by
        intro l
        rw [toReal_diagonalBlock]
        by_cases hli : l = i
        · rw [hli]
        · rw [Matrix.diagonal_apply_ne _ hli, Matrix.diagonal_apply_ne _ (Ne.symm hli)]
      rw [Finset.sum_congr rfl fun l _ => h l, Real.Zonotope.sum_diagonal_mul]
      exact Real.Zonotope.mul_coefficient (hbox i)
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [hz i, hsplit i, hd]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
