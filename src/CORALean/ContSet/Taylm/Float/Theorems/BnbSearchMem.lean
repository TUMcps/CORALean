module

public import CORALean.ContSet.Taylm.Float.Definitions.HasPiece
public import CORALean.ContSet.Taylm.Float.Operations.BnbSearch
public import CORALean.ContSet.Taylm.Float.Theorems.LeListMax
public import CORALean.ContSet.Taylm.Float.Theorems.ListMinLe

@[expose] public section

/-!
# The search encloses the value, whatever its box order and stopping test

Every step keeps a piece that holds the point and the value, and the hull holds every piece's
bounds.

## Inputs
* `step` – the refinement of the pieces
* `stop` – the stopping test
* `t` – a point
* `y` – the value there
* `fuel` – step budget
* `l` – the pieces
* `I` – the interval the search returns

## Hypotheses
* `hstep` – a step keeps a piece that holds the point and the value
* `hl` – one of the pieces holds them
* `hI` – the search ends with `I`

## Conclusion
* the value lies in the result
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

theorem Taylm.bnbSearch_mem {step : List ((Fin n → Interval 𝕋) × Interval 𝕋) →
      List ((Fin n → Interval 𝕋) × Interval 𝕋)} {stop : Interval 𝕋 → Interval 𝕋 → Bool}
    {t : Vec ℝ n} {y : ℝ} (hstep : ∀ l, Taylm.HasPiece l t y → Taylm.HasPiece (step l) t y)
    {fuel : ℕ} {l : List ((Fin n → Interval 𝕋) × Interval 𝕋)} (hl : Taylm.HasPiece l t y)
    {I : Interval 𝕋} (hI : I ∈ Taylm.bnbSearch step stop fuel l) : -- --- CONCL ---
    Taylm.IsInRange I y := by -- --- PROOF ---
  induction fuel generalizing l with
  | zero => simp [Taylm.bnbSearch] at hI
  | succ fuel ih =>
    simp only [Taylm.bnbSearch] at hI
    split_ifs at hI
    · -- the hull holds the bounds of the piece
      obtain ⟨p, hp, -, hy⟩ := hstep l hl
      rw [← Option.some.inj hI]
      exact ⟨(Taylm.listMin_le (fun p => p.2.inf) hp).trans hy.1,
        hy.2.trans (Taylm.le_listMax (fun p => p.2.sup) hp)⟩
    · exact ih (hstep l hl) hI

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
