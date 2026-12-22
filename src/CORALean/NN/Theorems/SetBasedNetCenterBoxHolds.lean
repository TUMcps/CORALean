module

public import CORALean.NN.Operations.SetBasedNetCenterBox
public import CORALean.Global.Float.SoundFloatArithmetic

@[expose] public section

/-!
# The center and radii of a box hold it

## Inputs
* `l` – the box's lower end
* `u` – its upper end
* `j` – a coordinate

## Hypotheses
* none

## Conclusion
* the box around the center holds `[l, u]` at the coordinate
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
private theorem SetBasedNet.aux_get_ofFn {α : Type} {m : ℕ} (f : Fin m → α) (j : Fin m) :
    (Vector.ofFn f).get j = f j := by
  rw [Vector.get]
  simp


-- =======================================  MAIN THEOREM  ======================================= --

theorem SetBasedNet.centerBox_holds (l u : Vector 𝕋 n) (j : Fin n) : -- --- CONCL ---
    toReal ((SetBasedNet.centerBox l u).1.get j) - toReal ((SetBasedNet.centerBox l u).2.get j) ≤
        toReal (l.get j) ∧
      toReal (u.get j) ≤
        toReal ((SetBasedNet.centerBox l u).1.get j) +
          toReal ((SetBasedNet.centerBox l u).2.get j) := by -- --- PROOF ---
  simp only [SetBasedNet.centerBox, SetBasedNet.aux_get_ofFn, toReal_half]
  have h1 := add_le_addUp (u.get j) (l.get j)
  have h2 := addDown_le_add (u.get j) (l.get j)
  have h3 := sub_le_subUp (u.get j) (l.get j)
  have h4 := sub_le_subUp (addUp (u.get j) (l.get j)) (addDown (u.get j) (l.get j))
  have h5 := add_le_addUp (subUp (u.get j) (l.get j))
    (subUp (addUp (u.get j) (l.get j)) (addDown (u.get j) (l.get j)))
  constructor <;> linarith

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
