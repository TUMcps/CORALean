module

public import CORALean.ContSet.Taylm.Float.Definitions.HasPiece
public import CORALean.ContSet.Taylm.Float.Operations.HalveFirstWidest
public import CORALean.ContSet.Taylm.Float.Theorems.HalveBoxCover

@[expose] public section

/-!
# One of the halves holds what the piece held

The point lies in one of the halves (`halveBox_cover`), whose bounds hold the value.

## Inputs
* `bnd` – the bounds on a box
* `t` – a point
* `y` – the value there
* `p` – the piece

## Hypotheses
* `hb` – the bounds of a box that holds the point hold the value
* `hp` – the point lies in the piece's box
* `hy` – the value lies in the piece's bounds

## Conclusion
* one of the halves holds the point and the value
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Taylm.halveFirstWidest_has {bnd : (Fin n → Interval 𝕋) → Interval 𝕋} {t : Vec ℝ n} {y : ℝ}
    (hb : ∀ B, Taylm.IsInBox B t → Taylm.IsInRange (bnd B) y)
    {p : (Fin n → Interval 𝕋) × Interval 𝕋} (hp : Taylm.IsInBox p.1 t)
    (hy : Taylm.IsInRange p.2 y) : -- --- CONCL ---
    Taylm.HasPiece (Taylm.halveFirstWidest bnd p) t y := by -- --- PROOF ---
  unfold Taylm.halveFirstWidest
  split
  · exact ⟨p, by simp, hp, hy⟩
  · rename_i β _
    rcases Taylm.halveBox_cover β hp with h | h
    · exact ⟨((Taylm.halveBox p.1 β).1, bnd (Taylm.halveBox p.1 β).1), by simp, h, hb _ h⟩
    · exact ⟨((Taylm.halveBox p.1 β).2, bnd (Taylm.halveBox p.1 β).2), by simp, h, hb _ h⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
