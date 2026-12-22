module

public import CORALean.NN.Operations.CrownNetEncloseAct
public import CORALean.NN.Theorems.GraphSlotsErrorsContainsAt
public import CORALean.NN.Theorems.ZonotopeContainsAtPlusExtend
public import CORALean.NN.Layers.Theorems.ReluRelaxationUnlessEncloses
public import CORALean.ContSet.Zonotope.Float.Theorems.ContainsAtMtimes
public import CORALean.ContSet.Conversion.Float.Theorems.ZonotopeIntervalContains

@[expose] public section

/-!
# A ReLU layer of the zonotope of a recorded chain holds its values

The input of the ReLU lies in the bounds recorded and in the zonotope's interval, so in the cut of
both, where the lines hold; the output lies in the set after the ReLU, at weights that extend the
input's.

## Inputs
* `p` – the neurons carried on as they are
* `l` – the recorded lower bounds
* `u` – the recorded upper bounds
* `s` – the neurons whose errors get a generator
* `Z` – the set before the ReLU
* `β` – weights
* `x` – a point of the set

## Hypotheses
* `hβ` – the weights lie in `[-1, 1]`
* `hx` – `Z` holds the point at `β`
* `h` – the point lies in the recorded bounds

## Conclusion
* the point lies in the lines' bounds, and its image in the set after, at weights that extend `β`
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic Matrix

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem CrownNet.encloseAct_holds (p : Fin n → Bool) (l u : Vec 𝕋 n) (s : GraphSlots 𝕋)
    (Z : Zonotope (Vec 𝕋 n)) {β : ℕ → ℝ} {x : Vec ℝ n} (hβ : ∀ j, |β j| ≤ 1)
    (hx : Z.ContainsAt (fun j => β j.1) x)
    (h : ∀ i, toReal (l i) ≤ x i ∧ x i ≤ toReal (u i)) : -- --- CONCL ---
    let R := CrownNet.encloseAct p l u s Z
    (∀ i, toReal (R.1.inf i) ≤ x i ∧ x i ≤ toReal (R.1.sup i)) ∧ Z.h ≤ R.2.h ∧
      ∃ β' : ℕ → ℝ, (∀ j, |β' j| ≤ 1) ∧ (∀ j < Z.h, β' j = β j) ∧
        R.2.ContainsAt (fun j => β' j.1)
          fun i => Real.reluUnless (p i) (x i) := by -- --- PROOF ---
  -- the cut of the zonotope's interval and the bounds holds the input
  have hI : ∀ i,
      toReal ((CrownNet.step_cutBox l u Z.interval.materialise).materialise.inf i) ≤ x i ∧
        x i ≤ toReal ((CrownNet.step_cutBox l u Z.interval.materialise).materialise.sup i) := by
    have hZ := Zonotope.interval_contains Z (Zonotope.mem_toSet_iff_containsAt.mpr ⟨_, hx⟩)
    rw [Interval.materialise_eq, Interval.materialise_eq]
    intro i
    simp only [CrownNet.step_cutBox]
    constructor
    · split_ifs
      · exact (h i).1
      · exact (hZ i).1
    · split_ifs
      · exact (h i).2
      · exact (hZ i).2
  -- the lines there
  generalize hIdef : (CrownNet.step_cutBox l u Z.interval.materialise).materialise = I at hI
  let R i := reluRelaxationUnless (p i) (reluSlope (𝕋 := 𝕋))
  let d : Vec 𝕋 n := fun i => (R i).slope (I.inf i) (I.sup i)
  let E : Interval (Vec 𝕋 n) := ⟨fun i => ((R i).box I).inf i, fun i => ((R i).box I).sup i⟩
  -- the slope map, entrywise, and the errors in the relaxation's box
  have hD : ∀ i, (toRealMat (diagonalBlock d) *ᵥ x) i = toReal (d i) * x i := fun i => by
    have : toRealMat (diagonalBlock d) = Matrix.diagonal (toRealVec d) := by
      funext i l
      exact toReal_diagonalBlock d i l
    rw [this, Matrix.mulVec_diagonal]
    rfl
  have hw : (fun i => Real.reluUnless (p i) (x i) - (toRealMat (diagonalBlock d) *ᵥ x) i) ∈
      E.toSet := by
    intro i
    have h1 := (reluRelaxationUnless_encloses (𝕋 := 𝕋) (p i) reluSlope).sound (hI i).1 (hI i).2
    have h2 := subDown_le_sub ((R i).offset (I.inf i) (I.sup i)) ((R i).error (I.inf i) (I.sup i))
    have h3 := add_le_addUp ((R i).offset (I.inf i) (I.sup i)) ((R i).error (I.inf i) (I.sup i))
    rw [abs_le] at h1
    -- the band around the line holds the error
    show toReal (subDown ((R i).offset (I.inf i) (I.sup i)) ((R i).error (I.inf i) (I.sup i))) ≤
        Real.reluUnless (p i) (x i) - (toRealMat (diagonalBlock d) *ᵥ x) i ∧
      Real.reluUnless (p i) (x i) - (toRealMat (diagonalBlock d) *ᵥ x) i ≤
        toReal (addUp ((R i).offset (I.inf i) (I.sup i)) ((R i).error (I.inf i) (I.sup i)))
    rw [hD i]
    constructor <;> linarith [h1.1, h1.2]
  obtain ⟨γ, hγ⟩ := GraphSlots.errors_containsAt (s.carry p) E hw
  obtain ⟨β', hβ', hag, hmem⟩ :=
    Zonotope.containsAt_plus_extend hβ (Zonotope.containsAt_mtimes (diagonalBlock d) hx) hγ
  have he : CrownNet.encloseAct p l u s Z = (I, (Zonotope.mtimes (diagonalBlock d) Z).plus
      ((s.carry p).errors E)) := by
    simp only [CrownNet.encloseAct, hIdef, Interval.materialise_eq E, Zonotope.materialise_eq,
      d, R, E]
  dsimp only
  rw [he]
  refine ⟨hI, Nat.le_add_right _ _, β', hβ', hag, ?_⟩
  convert hmem using 1
  funext i
  simp

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
