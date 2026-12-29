module

public import CORALean.ContSet.ConPolyZono.Float.ConPolyZono

@[expose] public section

/-!
# A constrained polynomial zonotope with its constraints relaxed by a tolerance

The points of factors in the unit box that miss each constraint `∑ₗ Aₗ αᴱˡ = b` by at most
`t (|b| + ∑ₗ |Aₗ|)`, and the points that differ from such a one by at most `t`, or that share of a
coordinate. At `t = 0` these are the points of the nominal set.

## Inputs
* `t` – the tolerance
* `cPZ` – constrained polynomial zonotope

## Output
* the points of the relaxed set
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def ConPolyZono.relaxed (t : ℝ) (cPZ : ConPolyZono 𝕋 (Vec 𝕋 n)) : Set (Vec ℝ n) :=
  {y | ∃ (α : Fin cPZ.p → ℝ) (β : Fin cPZ.qI → ℝ), (∀ k, |α k| ≤ 1) ∧ (∀ j, |β j| ≤ 1) ∧
    (∀ r, |∑ l, toReal (cPZ.cons.A r l) * ∏ k, α k ^ cPZ.cons.R k l - toReal (cPZ.cons.b r)| ≤
      t * (|toReal (cPZ.cons.b r)| + ∑ l, |toReal (cPZ.cons.A r l)|)) ∧
    ∀ i, |toReal (cPZ.c i) + ∑ l, toReal (cPZ.G l i) * ∏ k, α k ^ cPZ.E k l +
      ∑ j, toReal (cPZ.GI j i) * β j - y i| ≤ t * max 1 |y i|}

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
