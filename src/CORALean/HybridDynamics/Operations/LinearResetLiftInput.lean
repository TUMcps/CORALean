module

public import CORALean.Global.Interfaces
public import Mathlib.Data.List.FinRange

@[expose] public section

/-!
# `LinearReset.liftInput`

The input matrix of `linearReset/lift`: the columns of `B` move to the inputs `inputBind` of the
larger input space and its rows to the states `stateBind`; every other entry is `0`. With
`LinearReset.lift` for the matrix and the offset this is CORA.cpp's `LinearReset::lift`, whose
binds are free of repeats (for a repeated bind, as `LinearReset.lift`, the first).

Only places `0` and entries of `B`, so it runs at every scalar.

## Inputs
* `B` – input matrix
* `N` – global state dimension
* `M` – global input dimension
* `stateBind` – state index map
* `inputBind` – input index map

## Output
* the lifted input matrix
-/

-- Authors:       Claude Opus 5.5
-- Written:       17-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

variable {𝕋 : Type} [Scalar 𝕋] [ExactScalar 𝕋] {n m : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def LinearReset.liftInput (B : Mat 𝕋 n m) (N M : ℕ) (stateBind : Fin n → Fin N)
    (inputBind : Fin m → Fin M) : Mat 𝕋 N M :=
  -- the old state and the old input a new coordinate is bound to (for a repeated bind, the first)
  let src : Fin N → Option (Fin n) := fun i => (List.finRange n).find? (fun j => stateBind j = i)
  let srcIn : Fin M → Option (Fin m) := fun k => (List.finRange m).find? (fun j => inputBind j = k)
  Matrix.of fun i k =>
    match src i, srcIn k with
    | some j, some l => B j l
    | _, _ => 0

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
