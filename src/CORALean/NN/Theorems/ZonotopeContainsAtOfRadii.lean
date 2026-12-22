module

public import CORALean.NN.Operations.ZonotopeOfRadii
public import CORALean.ContSet.Zonotope.Float.Theorems.ContainsAtMtimes
public import CORALean.ContSet.Zonotope.Float.Theorems.ContainsAtPlus
public import CORALean.ContSet.Zonotope.Float.Theorems.MemToSetIffContainsAt
public import CORALean.ContSet.Zonotope.Float.Theorems.MemGeneratorError
public import CORALean.ContSet.Zonotope.Float.Theorems.Basic
public import CORALean.ContSet.Interval.Float.Theorems.Basic
public import CORALean.ContSet.Interval.Float.Theorems.PlusOuter
public import CORALean.ContSet.Interval.Float.Theorems.SubMemResidual
public import CORALean.ContSet.Conversion.Float.Theorems.ZonotopeIntervalContains
public import CORALean.ContSet.Conversion.Float.Theorems.IntervalZonotopeContains

@[expose] public section

/-!
# The zonotope of a box holds the box

Whatever entries have a generator: a listed entry's distance from the center is at its first
generator, the others lie in the error box.

## Inputs
* `own` – the entries with a generator
* `c` – the box's center
* `ρ` – its radii
* `x` – a point of the box

## Hypotheses
* `hx` – the point is within the radii of the center

## Conclusion
* the zonotope holds the point at some weights in `[-1, 1]`
-/

-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- An entry of a vector built entry by entry. -/
private theorem Zonotope.aux_get_ofFn {α : Type} {m : ℕ} (f : Fin m → α) (j : Fin m) :
    (Vector.ofFn f).get j = f j := by
  rw [Vector.get]
  simp

/-- Generators `ρ_i e_i` of the neurons of a list, the other radii in the error box, hold every
point within `ρ` of the center: a listed neuron's error is at its first generator. -/
private theorem Zonotope.aux_slots (own : List (Fin n)) (c ρ rest : Vec 𝕋 n) {x : Vec ℝ n}
    (hx : ∀ i, |x i - toReal (c i)| ≤ toReal (ρ i))
    (hr : ∀ i, rest i = if i ∈ own then FloatOps.zero else ρ i) : -- --- CONCL ---
    ∃ γ, (⟨own.length, c, fun g i => if own.get g = i then ρ i else FloatOps.zero,
      ⟨-rest, rest⟩⟩ : Zonotope (Vec 𝕋 n)).ContainsAt γ x := by -- --- PROOF ---
  let d : Fin n → ℝ := fun i => x i - toReal (c i)
  let γ : Fin own.length → ℝ := fun g =>
    if own.idxOf (own.get g) = g.val then d (own.get g) / toReal (ρ (own.get g)) else 0
  refine ⟨γ, fun g => ?_, fun i => if i ∈ own then 0 else d i, fun i => ?_, fun i => ?_⟩
  · -- the weights lie in `[-1, 1]`
    simp only [γ]
    split_ifs
    · rw [abs_div]
      exact div_le_one_of_le₀ ((hx _).trans (le_abs_self _)) (abs_nonneg _)
    · simp
  · -- the unlisted errors lie in the error box
    show toReal (FloatOps.neg (rest i)) ≤ (if i ∈ own then 0 else d i) ∧
      (if i ∈ own then 0 else d i) ≤ toReal (rest i)
    rw [toReal_neg, hr i]
    split_ifs
    · simp [toReal_zero]
    · exact abs_le.mp (hx i)
  · -- the sum over the generators is the error of a listed neuron
    show x i = toReal (c i) + ∑ g, toReal (if own.get g = i then ρ i else FloatOps.zero) * γ g +
      (if i ∈ own then 0 else d i)
    by_cases hi : i ∈ own
    · have hlt := List.idxOf_lt_length_of_mem hi
      have hg : own.get ⟨own.idxOf i, hlt⟩ = i := List.getElem_idxOf hlt
      rw [Finset.sum_eq_single ⟨own.idxOf i, hlt⟩ (fun g _ hne => ?_)
        (fun h => absurd (Finset.mem_univ _) h), if_pos hi, if_pos hg]
      · simp only [γ, hg, if_true]
        rcases eq_or_ne (toReal (ρ i)) 0 with h0 | h0
        · have h1 := hx i
          rw [h0] at h1
          rw [h0, zero_mul]
          linarith [abs_nonpos_iff.mp h1]
        · rw [mul_div_cancel₀ _ h0]
          simp only [d]
          ring
      · -- a later generator of the same neuron has the weight zero
        by_cases he : own.get g = i
        · have : own.idxOf (own.get g) ≠ g.val := fun h => hne (Fin.ext (by
            rw [he] at h
            exact h.symm))
          simp only [γ, if_neg this, mul_zero]
        · rw [if_neg he, toReal_zero, zero_mul]
    · rw [Finset.sum_eq_zero fun g _ => ?_, if_neg hi]
      · simp only [d]
        ring
      · rw [if_neg fun h : own.get g = i => hi (h ▸ List.get_mem own g), toReal_zero, zero_mul]


-- =======================================  MAIN THEOREM  ======================================= --

theorem Zonotope.containsAt_ofRadii (own : List (Fin n)) (c ρ : Vector 𝕋 n) {x : Vec ℝ n}
    (hx : ∀ i, |x i - toReal (c.get i)| ≤ toReal (ρ.get i)) : -- --- CONCL ---
    ∃ γ : ℕ → ℝ, (∀ g, |γ g| ≤ 1) ∧
      (Zonotope.ofRadii own c ρ).ContainsAt (fun g => γ g.1) x := by -- --- PROOF ---
  obtain ⟨γ, hγ⟩ := Zonotope.aux_slots own (fun i => c.get i) (fun i => ρ.get i)
    (fun i => (Vector.ofFn fun i => if i ∈ own then zero else ρ.get i).get i) hx
    fun i => Zonotope.aux_get_ofFn _ i
  -- the weights, zero past the generators
  refine ⟨fun g => if h : g < own.length then γ ⟨g, h⟩ else 0, fun g => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact hγ.1 _
    · simp
  · have e : (fun g : Fin own.length => if h : g.1 < own.length then γ ⟨g.1, h⟩ else 0) = γ :=
      funext fun g => dif_pos g.2
    show (Zonotope.ofRadii own c ρ).ContainsAt
      (fun g : Fin own.length => if h : g.1 < own.length then γ ⟨g.1, h⟩ else 0) x
    rw [e]
    exact hγ

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
