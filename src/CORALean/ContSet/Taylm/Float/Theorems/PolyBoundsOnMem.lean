module

public import CORALean.ContSet.Taylm.Float.Operations.PolyBoundsOn
public import CORALean.ContSet.Taylm.Float.Theorems.RangePowMem
public import CORALean.ContSet.Taylm.Float.Theorems.SumRangesMem
public import CORALean.ContSet.Taylm.Float.Theorems.TimesZeroInfMem
public import CORALean.ContSet.Taylm.Real.Operations.Basic

@[expose] public section

/-!
# The range of a term list over a box holds its values

Each factor and each partial product lies in its range, and so do the sums.

## Inputs
* `L` – terms of the polynomial
* `B` – box of the variables
* `t` – a point of the box

## Hypotheses
* `ht` – the point lies in the box

## Conclusion
* the polynomial's value at the point lies in the range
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

/-- A product over a list of variables, from any start. -/
private theorem Taylm.aux_foldl_mem {B : Fin n → Interval 𝕋} {t : Vec ℝ n} (ht : Taylm.IsInBox B t)
    (e : Fin n → ℕ) (l : List (Fin n)) {I : Interval 𝕋} {x : ℝ}
    (hI : Taylm.IsInRange I x) : -- --- CONCL ---
    Taylm.IsInRange (l.foldl (fun I k => Taylm.timesZeroInf I (Taylm.rangePow (B k) (e k))) I)
      (x * (l.map fun k => t k ^ e k).prod) := by -- --- PROOF ---
  induction l generalizing I x with
  | nil => simpa using hI
  | cons k l ih =>
    have hk := Taylm.rangePow_mem (ht k) (e k)
    rw [List.map_cons, List.prod_cons, ← mul_assoc]
    exact ih (Taylm.timesZeroInf_mem hI.1 hI.2 hk.1 hk.2)


-- =======================================  MAIN THEOREM  ======================================= --

theorem Taylm.polyBoundsOn_mem (L : List (𝕋 × (Fin n → ℕ))) {B : Fin n → Interval 𝕋} {t : Vec ℝ n}
    (ht : Taylm.IsInBox B t) : -- --- CONCL ---
    Taylm.IsInRange (Taylm.polyBoundsOn L B)
      (Real.Taylm.polyOf (L.map fun a => (toReal a.1, a.2)) t) := by -- --- PROOF ---
  have h := Taylm.sumRanges_mem (fun a : 𝕋 × (Fin n → ℕ) => (List.finRange n).foldl
      (fun I k => Taylm.timesZeroInf I (Taylm.rangePow (B k) (a.2 k))) ⟨a.1, a.1⟩) L
    (fun a => toReal a.1 * Real.Taylm.monomial a.2 t) (I := ⟨zero, zero⟩) (x := 0)
    (by simp [toReal_zero]) fun a _ => by
      have := Taylm.aux_foldl_mem ht a.2 (List.finRange n) (I := ⟨a.1, a.1⟩) (x := toReal a.1)
        ⟨le_rfl, le_rfl⟩
      rwa [← Fin.prod_univ_def] at this
  have e : Real.Taylm.polyOf (L.map fun a => (toReal a.1, a.2)) t
      = 0 + (L.map fun a => toReal a.1 * Real.Taylm.monomial a.2 t).sum := by
    simp only [Real.Taylm.polyOf, List.map_map, Function.comp_def, zero_add]
  rw [e]
  exact h

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
