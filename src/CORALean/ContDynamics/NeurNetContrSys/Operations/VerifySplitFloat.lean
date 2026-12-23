module

public import CORALean.ContDynamics.NeurNetContrSys.Definitions.SplitRun
public import CORALean.ContDynamics.NeurNetContrSys.Operations.HalvesFloat
public import CORALean.Global.StepOf

@[expose] public section

/-!
# The splits of verify with computed verdicts

CORA.cpp's tree of pieces (`verify.cpp`), the verdict of a piece computed: the whole set first; if
it is not verified and `depth > 1` the box is cut and each half is verified on its own, a failing
piece cut again up to `depth - 1` cuts in a row. The pieces are taken depth first, the lower half
first, and the tree stops at the first piece that fails at the last level. The dimension of a cut is
chosen by `cut`, which may keep a state of its own: every choice is sound.

## Inputs
* `whole` – the verdict of the whole set
* `verdict` – the verdict of a box
* `cut` – the dimension a box is cut at, and its next state
* `depth` – number of levels of the splits
* `lo` – lower ends of the box
* `hi` – upper ends of the box
* `c` – the state of `cut`

## Output
* the verdict and the pieces reached and verified
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ} {σ : Type}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- One piece with `r` further cuts allowed, after the run so far. -/
@[step_of NeurNetContrSys.verifySplitFloat]
def NeurNetContrSys.step_piece (verdict : Vec 𝕋 n → Vec 𝕋 n → Bool)
    (cut : σ → Vec 𝕋 n → Vec 𝕋 n → ℕ × σ) :
    ℕ → Vec 𝕋 n → Vec 𝕋 n → NeurNetContrSys.SplitRun 𝕋 n σ → NeurNetContrSys.SplitRun 𝕋 n σ
  | r, lo, hi, run =>
    let run := { run with reached := run.reached + 1 }
    if verdict lo hi then { run with leaves := run.leaves ++ [(lo, hi)] }
    else match r with
      | 0 => { run with verified := false }
      | r + 1 =>
        let (d, c) := cut run.state lo hi
        let (l, u) := NeurNetContrSys.halvesFloat lo hi d
        let low := NeurNetContrSys.step_piece verdict cut r l.1 l.2 { run with state := c }
        if low.verified then NeurNetContrSys.step_piece verdict cut r u.1 u.2 low else low


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The verdict of the whole set and of its splits. -/
def NeurNetContrSys.verifySplitFloat (whole : Bool) (verdict : Vec 𝕋 n → Vec 𝕋 n → Bool)
    (cut : σ → Vec 𝕋 n → Vec 𝕋 n → ℕ × σ) (depth : ℕ) (lo hi : Vec 𝕋 n) (c : σ) :
    NeurNetContrSys.SplitRun 𝕋 n σ :=
  -- 1. the whole set
  if whole then ⟨true, 1, [], c⟩
  else match depth with
    | 0 | 1 => ⟨false, 1, [], c⟩
    -- 2. the box cut at once, the two halves with `depth - 2` further cuts
    | r + 2 =>
      let (d, c) := cut c lo hi
      let (l, u) := NeurNetContrSys.halvesFloat lo hi d
      let low := NeurNetContrSys.step_piece verdict cut r l.1 l.2 ⟨true, 1, [], c⟩
      if low.verified then NeurNetContrSys.step_piece verdict cut r u.1 u.2 low else low

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
