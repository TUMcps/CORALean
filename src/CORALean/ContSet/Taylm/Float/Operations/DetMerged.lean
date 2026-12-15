module

public import CORALean.ContSet.Taylm.Float.Operations.Basic
public import CORALean.ContSet.Taylm.Float.Operations.TimesMerged

@[expose] public section

/-!
# `Taylm.detMerged`

The determinant of a square matrix of Taylor models as CORA.cpp's `Taylm::det` computes it: the
Laplace expansion along the first row, `A₀₀ · det M₀` first, then for `j = 1, 2, …` the term
`A₀ⱼ · det Mⱼ` added for an even `j` and subtracted for an odd one (`Taylm.plusMerged`,
`Taylm.minusMerged`), `Mⱼ` the matrix without its first row and its column `j`; each product
`Taylm.timesMerged` at the order of `A₀ⱼ`.

## Inputs
* none

## Output
* Taylor model of the determinant
-/

-- Authors:       Claude Opus 5.5
-- Written:       15-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def Taylm.detMerged : {d : ℕ} → (Fin (d + 1) → Fin (d + 1) → Taylm 𝕋 n) → Taylm 𝕋 n
  | 0, A => A 0 0
  | d + 1, A =>
    -- the term of column `j`: `A₀ⱼ` times the determinant of its minor
    let term := fun j : Fin (d + 2) =>
      Taylm.timesMerged (A 0 j).maxOrder (A 0 j)
        (Taylm.detMerged fun i l => A i.succ (j.succAbove l))
    -- the first term, then the others with alternating signs
    (List.finRange (d + 1)).foldl (fun D j =>
      if (j.val + 1) % 2 = 0 then D.plusMerged (term j.succ) else D.minusMerged (term j.succ))
      (term 0)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
