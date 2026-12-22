module

public import CORALean.NN.Operations.CrownNetEnclose
public import CORALean.NN.Definitions.CrownNetTraces
public import CORALean.NN.Theorems.ReluLayerEncloseLayerContainsAt
public import CORALean.NN.Theorems.GraphSlotsErrorsContainsAt
public import CORALean.NN.Theorems.ZonotopeContainsAtPlusExtend
public import CORALean.NN.Layers.Theorems.ReluRelaxationEncloses
public import CORALean.ContSet.Zonotope.Float.Theorems.ContainsAtMtimes
public import CORALean.ContSet.Conversion.Float.Theorems.ZonotopeIntervalContains

@[expose] public section

/-!
# The zonotope of a recorded ReLU chain holds its outputs

Layer by layer, at weights that extend those of the input. The input of a ReLU lies in the bounds
recorded and in the zonotope's interval, so in the cut of both, where the lines hold.

## Inputs
* `F` – the chain
* `s` – the neurons whose errors get a generator
* `Z` – the set of the inputs
* `β` – weights
* `x` – a point of the set
* `y` – its output

## Hypotheses
* `hβ` – the weights lie in `[-1, 1]`
* `hx` – `Z` holds the input at `β`
* `h` – the chain traces `x` to `y`

## Conclusion
* the zonotope holds `y` at some weights
-/

-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic Matrix

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n k : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem CrownNet.enclose_containsAt (F : CrownNet 𝕋 n k) (s : List (GraphSlots 𝕋))
    (Z : Zonotope (Vec 𝕋 n)) {β : ℕ → ℝ} {x : Vec ℝ n} {y : Vec ℝ k} (hβ : ∀ j, |β j| ≤ 1)
    (hx : Z.ContainsAt (fun j => β j.1) x) (h : F.Traces x y) : -- --- CONCL ---
    ∃ β' : ℕ → ℝ, (F.enclose s Z).ContainsAt (fun j => β' j.1) y := by -- --- PROOF ---
  induction F generalizing s β with
  | nil => exact ⟨β, h ▸ hx⟩
  | linear W b rest ih =>
    obtain ⟨-, β₁, hβ₁, -, hmem⟩ :=
      (⟨_, _, W, b, false⟩ : ReluLayer 𝕋).encloseLayer_containsAt .all #[] Z hβ hx
    exact ih s _ hβ₁ hmem h
  | split m rest ih => exact ih s Z hβ hx h
  | act l u sl bl su bu rest ih =>
    rename_i n k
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
        · exact (h.1 i).1
        · exact (hZ i).1
      · split_ifs
        · exact (h.1 i).2
        · exact (hZ i).2
    -- the lines there
    generalize hIdef : (CrownNet.step_cutBox l u Z.interval.materialise).materialise = I at hI
    let R := reluRelaxation (reluSlope (𝕋 := 𝕋))
    let d : Vec 𝕋 n := fun i => R.slope (I.inf i) (I.sup i)
    -- the slope map, entrywise, and the errors in the relaxation's box
    have hD : ∀ i, (toRealMat (diagonalBlock d) *ᵥ x) i = toReal (d i) * x i := fun i => by
      have : toRealMat (diagonalBlock d) = Matrix.diagonal (toRealVec d) := by
        funext i l
        exact toReal_diagonalBlock d i l
      rw [this, Matrix.mulVec_diagonal]
      rfl
    have hw : (fun i => Real.relu (x i) - (toRealMat (diagonalBlock d) *ᵥ x) i) ∈
        (R.box I).toSet := by
      intro i
      have h1 := (reluRelaxation_encloses (𝕋 := 𝕋) reluSlope).sound (hI i).1 (hI i).2
      have h2 := subDown_le_sub (R.offset (I.inf i) (I.sup i)) (R.error (I.inf i) (I.sup i))
      have h3 := add_le_addUp (R.offset (I.inf i) (I.sup i)) (R.error (I.inf i) (I.sup i))
      rw [abs_le] at h1
      -- the band around the line holds the error
      show toReal (subDown (R.offset (I.inf i) (I.sup i)) (R.error (I.inf i) (I.sup i))) ≤
          Real.relu (x i) - (toRealMat (diagonalBlock d) *ᵥ x) i ∧
        Real.relu (x i) - (toRealMat (diagonalBlock d) *ᵥ x) i ≤
          toReal (addUp (R.offset (I.inf i) (I.sup i)) (R.error (I.inf i) (I.sup i)))
      rw [hD i]
      constructor <;> linarith [h1.1, h1.2]
    obtain ⟨γ, hγ⟩ := GraphSlots.errors_containsAt (s.headD .all) (R.box I) hw
    obtain ⟨β', hβ', -, hmem⟩ :=
      Zonotope.containsAt_plus_extend hβ (Zonotope.containsAt_mtimes (diagonalBlock d) hx) hγ
    have he : (CrownNet.act l u sl bl su bu rest).enclose s Z = rest.enclose s.tail
        ((Zonotope.mtimes (diagonalBlock d) Z).plus ((s.headD .all).errors (R.box I))) := by
      simp only [CrownNet.enclose, hIdef, Interval.materialise_eq (R.box I),
        Zonotope.materialise_eq, d, R]
    rw [he]
    refine ih s.tail _ hβ' ?_ h.2
    convert hmem using 1
    funext i
    simp

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
