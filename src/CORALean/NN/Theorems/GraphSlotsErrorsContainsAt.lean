module

public import CORALean.NN.Operations.GraphSlotsErrors
public import CORALean.NN.Theorems.ZonotopeContainsAtOfRadii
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
# The errors of a layer lie in their zonotope

Whatever neurons get a generator (`Zonotope.containsAt_ofRadii`).

## Inputs
* `slots` – the neurons whose errors get a generator
* `I` – the box of the errors
* `x` – the errors

## Hypotheses
* `hx` – the errors lie in the box

## Conclusion
* the zonotope holds the errors at some weights
-/

-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- An entry of a vector built entry by entry. -/
private theorem GraphSlots.aux_get_ofFn {α : Type} {m : ℕ} (f : Fin m → α) (j : Fin m) :
    (Vector.ofFn f).get j = f j := by
  rw [Vector.get]
  simp

/-- A point of a box is within its radii of its center. -/
private theorem GraphSlots.aux_radius (I : Interval (Vec 𝕋 n)) {x : Vec ℝ n} (hx : x ∈ I.toSet)
    (i : Fin n) : -- --- CONCL ---
    |x i - toReal (I.center i)| ≤ toReal (I.radiusFrom i) := by -- --- PROOF ---
  have h1 : toReal (I.inf i) ≤ x i := (hx i).1
  have h2 : x i ≤ toReal (I.sup i) := (hx i).2
  have h3 := sub_le_subUp (I.sup i) (I.center i)
  have h4 := sub_le_subUp (I.center i) (I.inf i)
  simp only [Interval.radiusFrom, toReal_maximum]
  rw [abs_le]
  constructor
  · linarith [le_max_right (toReal (subUp (I.sup i) (I.center i)))
      (toReal (subUp (I.center i) (I.inf i)))]
  · linarith [le_max_left (toReal (subUp (I.sup i) (I.center i)))
      (toReal (subUp (I.center i) (I.inf i)))]


-- =======================================  MAIN THEOREM  ======================================= --

theorem GraphSlots.errors_containsAt (slots : GraphSlots 𝕋) (I : Interval (Vec 𝕋 n)) {x : Vec ℝ n}
    (hx : x ∈ I.toSet) : -- --- CONCL ---
    ∃ γ, (GraphSlots.errors slots I).ContainsAt γ x := by -- --- PROOF ---
  have key := fun s : GraphSlots 𝕋 => Zonotope.containsAt_ofRadii
    (s.pick fun i => (Vector.ofFn I.radiusFrom).get i) (Vector.ofFn I.center)
    (Vector.ofFn I.radiusFrom) (x := x) fun i => by
      simp only [GraphSlots.aux_get_ofFn]
      exact GraphSlots.aux_radius I hx i
  cases slots with
  | all => exact Zonotope.mem_toSet_iff_containsAt.mp (Interval.zonotope_contains I hx)
  | largest count weight => exact ⟨_, (key _).choose_spec.2⟩
  | nonzero => exact ⟨_, (key _).choose_spec.2⟩
  | leaving pass s => exact ⟨_, (key _).choose_spec.2⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
