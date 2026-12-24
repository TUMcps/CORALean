module

public import CORALean.NN.Operations.SetBasedNetOuterCenter
public import CORALean.NN.Theorems.SetBasedNetCenterBoxHolds

@[expose] public section

/-!
# The root of the search holds the box

Every point of the box of the property is within the radius of the center, for any roundings.

## Inputs
* `round32` – the roundings to binary32
* `l` – lower end of the box
* `u` – upper end of the box
* `z` – a point
* `j` – a coordinate

## Hypotheses
* `hz` – `z` lies in the box

## Conclusion
* `z` is within the radius of the center
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem SetBasedNet.outerCenter_holds (round32 : SetBasedNet.Round32 𝕋) {l u : Vec 𝕋 n}
    {z : Vec ℝ n} (hz : ∀ j, toReal (l j) ≤ z j ∧ z j ≤ toReal (u j)) (j : Fin n) : -- --- CONCL ---
    |z j - toReal ((outerCenter round32 l u).1.get j)| ≤
      toReal ((outerCenter round32 l u).2.get j) := by -- --- PROOF ---
  have h := centerBox_holds (Vector.ofFn (outerBox round32.near l u).1)
    (Vector.ofFn (outerBox round32.near l u).2) j
  have hget : ∀ f : Fin n → 𝕋, (Vector.ofFn f).get j = f j := fun f => by simp [Vector.get]
  -- the outer box holds the box
  rw [hget, hget] at h
  simp only [outerBox, toReal_minimum, toReal_maximum] at h
  have h1 := min_le_left (toReal (l j)) (toReal (round32.near (l j)))
  have h2 := le_max_left (toReal (u j)) (toReal (round32.near (u j)))
  rw [abs_le]
  simp only [outerCenter, outerBox]
  constructor <;> linarith [(hz j).1, (hz j).2, h.1, h.2]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
