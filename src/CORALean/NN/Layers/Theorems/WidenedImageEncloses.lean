module

public import CORALean.NN.Layers.Operations.WidenedImage
public import CORALean.Global.Float.SoundFloatArithmetic

@[expose] public section

/-!
# The widened image of a box holds the images of its points

## Inputs
* `w` – the margin's share
* `W` – the matrix
* `b` – the offset
* `lo` – the box's lower ends
* `hi` – its upper ends
* `t` – a point
* `i` – a row

## Hypotheses
* `hw` – the share is not negative
* `hl` – `t` is at least the lower ends
* `hu` – and at most the upper ones

## Conclusion
* every row of `W t + b` lies in the widened image
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float Float.FloatOps Float.SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {m n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem widenedImage_encloses {w : 𝕋} (hw : 0 ≤ toReal w) (W : Mat 𝕋 m n) (b : Vec 𝕋 m)
    (lo hi : Vec 𝕋 n) {t : Vec ℝ n} (hl : ∀ j, toReal (lo j) ≤ t j)
    (hu : ∀ j, t j ≤ toReal (hi j)) (i : Fin m) : -- --- CONCL ---
    let I := widenedImage w W b lo hi
    let v := ∑ j, toReal (W i j) * t j + toReal (b i)
    toReal (I.inf i) ≤ v ∧ v ≤ toReal (I.sup i) := by -- --- PROOF ---
  intro I v
  set mid := step_boxMid lo hi with hmid
  set rad := step_boxRad lo hi with hrad
  -- every entry within the radius of the middle
  have hdev : ∀ j, |t j - toReal (mid j)| ≤ toReal (rad j) := by
    intro j
    -- the middle's two roundings and the width
    have h3 := addDown_le_add (lo j) (hi j)
    have h4 := add_le_addUp (lo j) (hi j)
    have h5 := sub_le_subUp (hi j) (lo j)
    have h6 := sub_le_subUp (addUp (lo j) (hi j)) (addDown (lo j) (hi j))
    have h7 := add_le_addUp (half (subUp (hi j) (lo j)))
      (half (subUp (addUp (lo j) (hi j)) (addDown (lo j) (hi j))))
    rw [toReal_half, toReal_half] at h7
    have hm : toReal (mid j) = toReal (addDown (lo j) (hi j)) / 2 := by
      rw [hmid, step_boxMid, toReal_half]
    have hr : toReal (rad j) = toReal (addUp (half (subUp (hi j) (lo j)))
        (half (subUp (addUp (lo j) (hi j)) (addDown (lo j) (hi j))))) := by
      rw [hrad, step_boxRad]
    have := hl j
    have := hu j
    rw [hm, hr, abs_le]
    constructor <;> linarith
  -- the deviation of the sum from the center's image
  have hsum : |∑ j, toReal (W i j) * t j - ∑ j, toReal (W i j) * toReal (mid j)|
      ≤ ∑ j, toReal (absolute (W i j)) * toReal (rad j) := by
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
    rw [← mul_sub, abs_mul, toReal_absolute]
    exact mul_le_mul_of_nonneg_left (hdev j) (abs_nonneg _)
  have hr := le_dotUp (fun j => absolute (W i j)) rad
  have hr0 : 0 ≤ ∑ j, toReal (absolute (W i j)) * toReal (rad j) := le_trans (abs_nonneg _) hsum
  -- the center's image between its two roundings
  have hcD := dotDown_le (W i) mid
  have hcU := le_dotUp (W i) mid
  have hbD := addDown_le_add (dotDown (W i) mid) (b i)
  have hbU := add_le_addUp (dotUp (W i) mid) (b i)
  have hcost := sub_le_subUp (addUp (dotUp (W i) mid) (b i)) (addDown (dotDown (W i) mid) (b i))
  -- the margin is not negative
  set s := addUp (addUp (dotUp (fun j => absolute (W i j)) fun j => absolute (mid j))
    (absolute (b i))) (dotUp (fun j => absolute (W i j)) rad) with hs
  have hm0 : 0 ≤ toReal s := by
    have h1 := le_dotUp (fun j => absolute (W i j)) fun j => absolute (mid j)
    have h2 : 0 ≤ ∑ j, toReal (absolute (W i j)) * toReal (absolute (mid j)) :=
      Finset.sum_nonneg fun j _ => by
        rw [toReal_absolute, toReal_absolute]; exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have h3 := add_le_addUp (dotUp (fun j => absolute (W i j)) fun j => absolute (mid j))
      (absolute (b i))
    have h4 : _ ≤ toReal s := add_le_addUp (addUp (dotUp (fun j => absolute (W i j))
      fun j => absolute (mid j)) (absolute (b i))) (dotUp (fun j => absolute (W i j)) rad)
    have h5 : 0 ≤ toReal (absolute (b i)) := by rw [toReal_absolute]; exact abs_nonneg _
    linarith
  -- the half-width: `r`, the margin and the gap of the center's roundings
  have hmargin := mul_le_mulUp s w
  have hmw := mul_nonneg hm0 hw
  set margin := mulUp s w
  have hw1 := add_le_addUp (dotUp (fun j => absolute (W i j)) rad) margin
  have hw2 := add_le_addUp (addUp (dotUp (fun j => absolute (W i j)) rad) margin)
    (subUp (addUp (dotUp (W i) mid) (b i)) (addDown (dotDown (W i) mid) (b i)))
  have hwid : toReal (step_boxWidth w W b lo hi i)
      = toReal (addUp (addUp (dotUp (fun j => absolute (W i j)) rad) margin)
        (subUp (addUp (dotUp (W i) mid) (b i)) (addDown (dotDown (W i) mid) (b i)))) := by
    rw [step_boxWidth]
  -- the two ends of the box
  set c := addDown (dotDown (W i) mid) (b i) with hc
  have hinf := subDown_le_sub c (step_boxWidth w W b lo hi i)
  have hsup := add_le_addUp c (step_boxWidth w W b lo hi i)
  rw [abs_le] at hsum
  constructor
  · show toReal (subDown c (step_boxWidth w W b lo hi i)) ≤ _
    linarith
  · show _ ≤ toReal (addUp c (step_boxWidth w W b lo hi i))
    linarith

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
