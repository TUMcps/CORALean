module

public import CORALean.DiscrDynamics.Road.Operations.DeviationProbabilityFloat
public import CORALean.DiscrDynamics.Road.Theorems.VehicleBodyFloatMass
public import CORALean.Global.Float.Instances.Real.Instances
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# The deviation probabilities keep the probability of the lane change

At `ℝ` with the cells of CORA's road, `Road.deviationProbabilityFloat` gives no negative
probability, and both its 16 probabilities and its 14 displayed ones have the total of the
probabilities of the states of the lane change.

## Inputs
* `std` – dividers of the 8 cells of constant driving
* `field` – dividers of the 16 cells of both lanes
* `body` – dividers of the 14 displayed cells
* `lc` – probability of every state of the change

## Hypotheses
* `std_eq` – 8 cells of width `1/2` from `-2`
* `field_eq` – 16 cells of width `1/2` from `-4`
* `body_eq` – 14 cells of width `4/7` from `-4`
* `lc_nonneg` – no probability is negative

## Conclusion
* nothing is negative and both totals are the total of `lc`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- Every state is at most one lane width from the middle. -/
private theorem Road.aux_offsets (i : Fin 11) : -- --- CONCL ---
    -2 ≤ Road.step_offsetsFloat (𝕋 := ℝ) i ∧
      Road.step_offsetsFloat (𝕋 := ℝ) i ≤ 2 := by -- --- PROOF ---
  have h : Road.step_offsetsFloat (𝕋 := ℝ) i =
      ![-2, -48 / 25, -42 / 25, -32 / 25, -18 / 25, 0,
        18 / 25, 32 / 25, 42 / 25, 48 / 25, 2] i := by
    fin_cases i <;>
      simp [Road.step_offsetsFloat, addUp, mulUp, divUp, neg, one, zero, FloatOps.half,
        List.range_succ] <;> norm_num
  rw [h]
  fin_cases i <;> norm_num

/-- The weights of constant driving: none negative, total one, on the middle four cells. -/
private theorem Road.aux_standard : -- --- CONCL ---
    (∀ i : Fin 8, 0 ≤ Road.step_standardDeviationFloat (𝕋 := ℝ) i) ∧
      ∑ i : Fin 8, Road.step_standardDeviationFloat (𝕋 := ℝ) i = 1 ∧
      ∀ i : Fin 8, Road.step_standardDeviationFloat (𝕋 := ℝ) i ≠ 0 →
        2 ≤ i.val ∧ i.val ≤ 5 := by -- --- PROOF ---
  have h : ∀ i, Road.step_standardDeviationFloat (𝕋 := ℝ) i =
      ![0, 0, 1 / 6, 1 / 3, 1 / 3, 1 / 6, 0, 0] i := by
    intro i
    fin_cases i <;>
      simp [Road.step_standardDeviationFloat, addUp, divUp, one, zero] <;> norm_num
  refine ⟨fun i => ?_, ?_, fun i => ?_⟩
  · rw [h]
    fin_cases i <;> norm_num
  · simp only [h, Fin.sum_univ_eight]
    simp [Matrix.cons_val]
    norm_num
  · rw [h]
    fin_cases i <;> norm_num

/-- A fold of products is the sum of them. -/
private theorem Road.aux_weighted (f : Fin 11 → ℝ) : -- --- CONCL ---
    (List.finRange 11).foldl (fun q i => addUp q (f i)) zero = ∑ i, f i := by -- --- PROOF ---
  have fold : ∀ (l : List (Fin 11)) (s : ℝ),
      l.foldl (fun q i => addUp q (f i)) s = s + (l.map f).sum := by
    intro l
    induction l with
    | nil => intro s; simp
    | cons i l ih =>
      intro s
      rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
      exact add_assoc s (f i) _
  rw [fold, Fin.sum_univ_def]
  exact zero_add _


/-- The two parts of the result: the weighted states, and their spread over the body. -/
private theorem Road.aux_parts {𝕋 : Type} [FloatOps 𝕋] (std : Fin 9 → 𝕋) (field : Fin 17 → 𝕋)
    (body : Fin 15 → 𝕋) (lc : Fin 11 → 𝕋) :
    (∀ k, (Road.deviationProbabilityFloat std field body lc).1 k =
      (List.finRange 11).foldl (fun q i => addUp q (mulUp (lc i) (Road.vehicleBodyFloat
        (fun k => addUp (std k) (Road.step_offsetsFloat i)) field zero
        Road.step_standardDeviationFloat k))) zero) ∧
    (Road.deviationProbabilityFloat std field body lc).2 = Road.vehicleBodyFloat field body
      (addUp one one) (Road.deviationProbabilityFloat std field body lc).1 :=
  ⟨fun _ => rfl, rfl⟩


-- =======================================  MAIN THEOREM  ======================================= --

theorem Road.deviationProbabilityFloat_mass (std : Fin 9 → ℝ) (field : Fin 17 → ℝ)
    (body : Fin 15 → ℝ) (lc : Fin 11 → ℝ) (std_eq : ∀ k : Fin 9, std k = -2 + k.val / 2)
    (field_eq : ∀ k : Fin 17, field k = -4 + k.val / 2)
    (body_eq : ∀ k : Fin 15, body k = -4 + 4 * k.val / 7)
    (lc_nonneg : ∀ i, 0 ≤ lc i) : -- --- CONCL ---
    let p := Road.deviationProbabilityFloat std field body lc
    (∀ k, 0 ≤ p.1 k) ∧ (∀ k, 0 ≤ p.2 k) ∧ ∑ k, p.1 k = ∑ i, lc i ∧
      ∑ k, p.2 k = ∑ i, lc i := by -- --- PROOF ---
  intro p
  -- every state is a distribution on the cells -3 to 3
  set state := fun i : Fin 11 => Road.vehicleBodyFloat
    (fun k => std k + Road.step_offsetsFloat (𝕋 := ℝ) i) field 0
    (Road.step_standardDeviationFloat (𝕋 := ℝ)) with hstate
  have each : ∀ i, (∀ k, 0 ≤ state i k) ∧ ∑ k, state i k = 1 ∧
      ∀ k : Fin 16, state i k ≠ 0 → 2 ≤ k.val ∧ k.val ≤ 13 := by
    intro i
    have off := Road.aux_offsets i
    have mass := Road.vehicleBodyFloat_mass
      (fun k => std k + Road.step_offsetsFloat (𝕋 := ℝ) i) field 0
      (Road.step_standardDeviationFloat (𝕋 := ℝ)) le_rfl
      (fun j => by
        simp only [std_eq, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
        linarith)
      (fun j => by
        simp only [field_eq, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
        linarith)
      -- the two lanes cover every shifted cell
      (fun j _ => by
        have hj : (j.val : ℝ) ≤ 7 := by exact_mod_cast Nat.le_of_lt_succ j.isLt
        have h0 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
        simp only [std_eq, field_eq, Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_last,
          Nat.cast_add, Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat]
        exact ⟨by linarith, by linarith⟩)
      Road.aux_standard.1
    -- the total of the weights, and no mass outside the cells from -3 to 3
    refine ⟨mass.1, mass.2.1.trans Road.aux_standard.2.1, fun k hk => ?_⟩
    by_contra out
    refine hk (mass.2.2 k fun j hj => ?_)
    obtain ⟨j2, j5⟩ := Road.aux_standard.2.2 j hj
    have j2' : (2 : ℝ) ≤ j.val := by exact_mod_cast j2
    have j5' : (j.val : ℝ) ≤ 5 := by exact_mod_cast j5
    simp only [std_eq, field_eq, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    rcases not_and_or.1 out with low | high
    · have : (k.val : ℝ) ≤ 1 := by exact_mod_cast (by omega : k.val ≤ 1)
      exact Or.inl (by linarith)
    · have : (14 : ℝ) ≤ k.val := by exact_mod_cast (by omega : 14 ≤ k.val)
      exact Or.inr (by linarith)
  -- the raw probabilities are the weighted states
  have parts := Road.aux_parts std field body lc
  have raw : ∀ k, p.1 k = ∑ i, lc i * state i k := fun k =>
    (parts.1 k).trans (Road.aux_weighted fun i => lc i * state i k)
  have raw_nonneg : ∀ k, 0 ≤ p.1 k := fun k => by
    rw [raw]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (lc_nonneg i) ((each i).1 k)
  have raw_total : ∑ k, p.1 k = ∑ i, lc i := by
    simp only [raw]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, (each i).2.1, mul_one]
  have support : ∀ k : Fin 16, p.1 k ≠ 0 → 2 ≤ k.val ∧ k.val ≤ 13 := fun k hk => by
    rw [raw] at hk
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    exact (each i).2.2 k (right_ne_zero_of_mul hi)
  -- and the body keeps their total: it covers the widened cells that carry probability
  have two : (addUp one one : ℝ) = 2 := by
    change (1 : ℝ) + 1 = 2
    norm_num
  have spread := Road.vehicleBodyFloat_mass field body 2 p.1 zero_le_two
    (fun j => by
      simp only [field_eq, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      linarith)
    -- the displayed cells do not decrease
    (fun j => by
      simp only [body_eq, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      linarith)
    (fun j hj => by
      obtain ⟨j2, j13⟩ := support j hj
      have j2' : (2 : ℝ) ≤ j.val := by exact_mod_cast j2
      have j13' : (j.val : ℝ) ≤ 13 := by exact_mod_cast j13
      simp only [field_eq, body_eq, Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_last,
        Nat.cast_add, Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat]
      exact ⟨by linarith, by linarith⟩)
    raw_nonneg
  have shown_eq : p.2 = Road.vehicleBodyFloat field body 2 p.1 := by
    rw [← two]
    exact parts.2
  rw [shown_eq]
  exact ⟨raw_nonneg, spread.1, raw_total, spread.2.1.trans raw_total⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
