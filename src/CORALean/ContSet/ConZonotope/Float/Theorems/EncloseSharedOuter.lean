module

public import CORALean.ContSet.ConZonotope.Float.Operations.EncloseShared
public import CORALean.ContSet.ConZonotope.Float.Theorems.MemNominalSet
public import CORALean.ContSet.HPolytope.Float.Theorems.MemNominalIff
public import CORALean.ContSet.Zonotope.Float.Theorems.LinCombWitness

@[expose] public section

/-!
# `ConZonotope.encloseShared` holds every segment between the two constrained sets

The point of factors `β` of `L` and `γ` of `S`, both obeying the constraints on the common ones,
is the point of `linComb` at the coefficients of `linComb_witness`. Those on the half sums are
`λ β + (1 - λ) γ`, which obey the constraints again; CORA's order only permutes the columns.

## Inputs
* `L` – zonotope part of the operand with the more generators
* `S` – zonotope part of the other operand
* `Ae` – constraints on the common factors
* `be` – their offsets
* `β` – factors of `L`
* `γ` – factors of `S`
* `lam` – weight
* `e` – error point of `L`
* `f` – error point of `S`

## Hypotheses
* `hk` – `S.h ≤ L.h`
* `hβ` – `β` lies in the unit cube
* `hγ` – `γ` lies in the unit cube
* `hAβ` – the common factors of `β` obey the constraints
* `hAγ` – `γ` obeys the constraints
* `hl0` – `0 ≤ lam`
* `hl1` – `lam ≤ 1`
* `he` – `e` lies in the box of `L`
* `hf` – `f` lies in the box of `S`

## Conclusion
* the point of the segment lies in the result
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n q a k : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- CORA's order permutes the columns. -/
private theorem aux_sharedCol_bijective (hk : k ≤ a) :
    Function.Bijective (ConZonotope.step_sharedCol hk) := by
  refine Finite.injective_iff_bijective.mp fun i j h => Fin.ext ?_
  simp only [ConZonotope.step_sharedCol] at h
  split_ifs at h <;> simp only [Fin.ext_iff] at h <;> omega


-- =======================================  MAIN THEOREM  ======================================= --

theorem ConZonotope.encloseShared_outer (L S : Zonotope (Vec 𝕋 n)) (hk : S.h ≤ L.h)
    (Ae : Mat 𝕋 q S.h) (be : Vec 𝕋 q) (β : Fin L.h → ℝ) (γ : Fin S.h → ℝ)
    (hβ : ∀ j, |β j| ≤ 1) (hγ : ∀ j, |γ j| ≤ 1)
    (hAβ : ∀ r, ∑ j, toReal (Ae r j) * β (Fin.castLE hk j) = toReal (be r))
    (hAγ : ∀ r, ∑ j, toReal (Ae r j) * γ j = toReal (be r)) {lam : ℝ} (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) {e f : Vec ℝ n} (he : e ∈ L.I_error.toSet)
    (hf : f ∈ S.I_error.toSet) : -- --- CONCL ---
    (fun i => lam * (toReal (L.c i) + (∑ j, toReal (L.G j i) * β j) + e i)
        + (1 - lam) * (toReal (S.c i) + (∑ j, toReal (S.G j i) * γ j) + f i))
      ∈ (ConZonotope.encloseShared L S hk Ae be).toSet := by -- --- PROOF ---
  obtain ⟨hw, r, hr, h⟩ := Zonotope.linComb_witness L S β γ hβ hγ hl0 hl1 he hf
  set w : Fin (L.h + S.h + 1) → ℝ := Fin.append (Fin.append
    (Real.Zonotope.pairCoeffSum β γ lam) (Real.Zonotope.pairCoeffDiff β γ lam))
    (fun _ : Fin 1 => 2 * lam - 1) with hwdef
  -- the coefficients in CORA's order
  set σ := ConZonotope.step_sharedCol (a := L.h) hk with hσ
  set v : Fin (L.h + S.h + 1) → ℝ := fun j => w (σ j) with hv
  -- the constraints read the half sums only, whose coefficients are `λ β + (1 - λ) γ`
  have hcon : ∀ t, ∑ j : Fin (L.h + S.h + 1),
      toReal (if h : (j : ℕ) < S.h then Ae t ⟨j, h⟩ else zero) * v j = toReal (be t) := by
    intro t
    have hsplit : L.h + S.h + 1 = S.h + (L.h + 1) := by omega
    rw [← Fin.sum_congr' _ hsplit.symm, Fin.sum_univ_add]
    have hz : ∀ j : Fin (L.h + 1), ¬ S.h + (j : ℕ) < S.h := fun j => by omega
    simp only [Fin.val_cast, Fin.val_castAdd, Fin.is_lt, dif_pos, Fin.val_natAdd, hz, dif_neg,
      not_false_eq_true, toReal_zero, zero_mul, Finset.sum_const_zero, add_zero]
    -- a half sum's coefficient is the weighted sum of the two factors
    have hvj : ∀ j : Fin S.h, v (Fin.cast hsplit.symm (Fin.castAdd (L.h + 1) j))
        = lam * β (Fin.castLE hk j) + (1 - lam) * γ j := fun j => by
      have hj : σ (Fin.cast hsplit.symm (Fin.castAdd (L.h + 1) j))
          = Fin.castAdd 1 (Fin.castAdd S.h (Fin.castLE hk j)) := by
        rw [hσ, ConZonotope.step_sharedCol, dif_pos (by simp)]
        exact Fin.ext rfl
      simp only [hv, hj, hwdef, Fin.append_left, Real.Zonotope.pairCoeffSum, Fin.val_castLE,
        Fin.is_lt, dif_pos, Fin.eta]
    calc _ = lam * (∑ j, toReal (Ae t j) * β (Fin.castLE hk j))
          + (1 - lam) * ∑ j, toReal (Ae t j) * γ j := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by rw [hvj j]; ring
      _ = toReal (be t) := by rw [hAβ t, hAγ t]; ring
  -- the nominal point at those coefficients, and the box
  refine ⟨fun i => toReal (Zonotope.midpoint L.c S.c i)
      + ∑ j, toReal (Zonotope.linCombG halfDown addDown subDown L S i (σ j)) * v j,
    ConZonotope.mem_nominalSet_iff.mpr ⟨v, fun j => hw (σ j), ?_, fun i => rfl⟩, r, hr, ?_⟩
  · refine HPolytope.mem_nominal_iff.mpr ⟨fun i => i.elim0, fun t => ?_⟩
    have h0 : (toRealMat (ConZonotope.encloseShared L S hk Ae be).P.Ae *ᵥ v) t
        = toReal (be t) := hcon t
    change |_ - toReal (be t)| ≤ |toReal (zero : 𝕋)|
    rw [h0, sub_self, abs_zero]
    exact abs_nonneg _
  · funext i
    have hperm := Equiv.sum_comp (Equiv.ofBijective σ (aux_sharedCol_bijective hk))
      fun j => toReal (Zonotope.linCombG halfDown addDown subDown L S i j) * w j
    simp only [Equiv.ofBijective_apply] at hperm
    simp only [Pi.add_apply, hv, hperm]
    exact (h i).symm

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
