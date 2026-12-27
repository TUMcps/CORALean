module

public import CORALean.ContSet.Interval.Float.Operations.CubicBox
public import CORALean.ContSet.Interval.Float.Theorems.Basic
public import CORALean.ContSet.Interval.Float.Theorems.MtimesIntervalMatOuter

@[expose] public section

/-!
# `Interval.cubicBox` holds the cubic forms

Each interval product holds the product of the members, so the box of the sums holds the sum, and
the box of the two roundings of `1/6` holds `1/6`.

## Inputs
* `T` – the boxes of the matrices
* `z` – the box of the argument
* `C` – matrices of the boxes
* `v` – an argument in its box

## Hypotheses
* `hC` – the matrices lie in their boxes
* `hv` – the argument lies in its box

## Conclusion
* the values of the cubic forms lie in the box
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic Matrix

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {d n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- An entry of a vector built from a function. -/
private theorem aux_get_ofFn {α : Type} {k : ℕ} (g : Fin k → α) (i : Fin k) :
    (Vector.ofFn g).get i = g i := by
  show (Vector.ofFn g)[i.val] = g i
  simp

/-- A product of members lies in the product of the boxes. -/
private theorem aux_mulVec_mem {m k : ℕ} {M : Interval (Mat 𝕋 m k)} {I : Interval (Vec 𝕋 k)}
    {A : Mat ℝ m k} {x : Vec ℝ k} (hA : A ∈ M.toSet) (hx : x ∈ I.toSet) :
    A *ᵥ x ∈ (Interval.mtimesIntervalMat M I).toSet :=
  Interval.mtimesIntervalMat_outer _ _ (Set.mem_iUnion₂.mpr ⟨A, hA, _, hx, rfl⟩)

/-- The two roundings of `1/6` lie around it. -/
private theorem aux_sixth : -- --- CONCL ---
    toReal (Interval.step_sixth (𝕋 := 𝕋)).1 ≤ 1 / 6
      ∧ 1 / 6 ≤ toReal (Interval.step_sixth (𝕋 := 𝕋)).2 := by -- --- PROOF ---
  unfold Interval.step_sixth
  -- `6` between its two roundings
  have h1 := addDown_le_add (one : 𝕋) one
  have h2 := addDown_le_add (addDown (one : 𝕋) one) one
  have h3 := addDown_le_add (addDown (addDown (one : 𝕋) one) one) (addDown (addDown one one) one)
  have k1 := add_le_addUp (one : 𝕋) one
  have k2 := add_le_addUp (addUp (one : 𝕋) one) one
  have k3 := add_le_addUp (addUp (addUp (one : 𝕋) one) one) (addUp (addUp one one) one)
  rw [toReal_one] at h1 h2 k1 k2
  dsimp only
  split_ifs with h
  · -- the quotients by the two roundings
    have hpos := toReal_lt_of_ltStrict h
    rw [toReal_zero] at hpos
    have hU : 6 ≤ toReal (addUp (addUp (addUp (one : 𝕋) one) one) (addUp (addUp one one) one)) := by
      linarith
    have hD : toReal (addDown (addDown (addDown (one : 𝕋) one) one) (addDown (addDown one one) one))
        ≤ 6 := by linarith
    refine ⟨(divDown_le_div _ _ (by linarith)).trans ?_, le_trans ?_ (div_le_divUp _ _ hpos)⟩ <;>
      rw [toReal_one]
    · exact one_div_le_one_div_of_le (by norm_num) hU
    · exact one_div_le_one_div_of_le hpos hD
  · rw [toReal_zero, toReal_one]
    norm_num


-- =======================================  MAIN THEOREM  ======================================= --

theorem Interval.cubicBox_outer {T : Fin n → Fin d → Interval (Mat 𝕋 d d)}
    {z : Interval (Vec 𝕋 d)} {C : Fin n → Fin d → Mat ℝ d d} {v : Vec ℝ d}
    (hC : ∀ i j, C i j ∈ (T i j).toSet) (hv : v ∈ z.toSet) : -- --- CONCL ---
    (fun i => (∑ j, v j * (v ⬝ᵥ (C i j *ᵥ v))) / 6)
      ∈ (Interval.cubicBox T z).toSet := by -- --- PROOF ---
  simp only [Interval.cubicBox, Interval.materialise_eq, aux_get_ofFn]
  -- the rows, the forms and the sums, each in its product
  let N : Fin n → Interval (Mat 𝕋 d d) := fun i =>
    ⟨fun j l => (Interval.mtimesIntervalMat (T i j) z).inf l,
      fun j l => (Interval.mtimesIntervalMat (T i j) z).sup l⟩
  have hN : ∀ i, (fun j l => (C i j *ᵥ v) l : Mat ℝ d d) ∈ (N i).toSet :=
    fun i p => aux_mulVec_mem (hC i p.1) hv p.2
  have hq : (fun i j => ((fun j l => (C i j *ᵥ v) l : Mat ℝ d d) *ᵥ v) j : Mat ℝ n d) ∈
      (⟨fun i j => (Interval.mtimesIntervalMat (N i) z).inf j,
        fun i j => (Interval.mtimesIntervalMat (N i) z).sup j⟩ : Interval (Mat 𝕋 n d)).toSet :=
    fun p => aux_mulVec_mem (hN p.1) hv p.2
  have hs := aux_mulVec_mem hq hv
  have hc : (fun _ => 1 / 6 : Vec ℝ n) ∈ (⟨fun _ => (Interval.step_sixth (𝕋 := 𝕋)).1,
      fun _ => (Interval.step_sixth (𝕋 := 𝕋)).2⟩ : Interval (Vec 𝕋 n)).toSet := fun _ => aux_sixth
  -- the product with a sixth, term by term the sum of the claim
  convert Interval.times_outer _ _ ⟨_, hs, _, hc, rfl⟩ using 1
  funext i
  simp only [Matrix.mulVec, dotProduct]
  rw [div_eq_mul_one_div]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]
  congr 1
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
