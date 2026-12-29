module

public import CORALean.Global.StepOf
public import CORALean.ContSet.SpectraShadow.Float.SpectraShadow
public import CORALean.Global.LinProg.HalfspaceRows
public import CORALean.Global.Float.Interfaces

@[expose] public section

/-!
# Whether rows follow from the matrix inequality of a shadow

CORA.cpp splits the inequality `A₀ + ∑ βₗ Aₗ ⪰ 0` into linear rows where it can. Each is checked
against the stored entries: an inequality is a diagonal entry, `(A₀)ᵢᵢ + ∑ βₗ (Aₗ)ᵢᵢ ≥ 0`; an
equality an entry whose row has the diagonal entry zero for all variables, or two opposite diagonal
entries.

## Inputs
* `S` – spectrahedral shadow
* `H` – rows in its variables

## Output
* whether every row is one of these
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {α : Type}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- Whether `row · β = b` is `s` times the statement that the entry `(i, j)` is zero. -/
@[step_of SpectraShadow.impliedRows]
def SpectraShadow.step_isEntry (S : SpectraShadow 𝕋 α) (i j : Fin S.k) (row : Array 𝕋) (b : 𝕋)
    (s : ℚ) : Bool :=
  (s * ToRat.toRat b = ToRat.toRat (S.A₀ i j) ∧
    ∀ l : Fin S.m, s * ToRat.toRat (row.getD l zero) = -ToRat.toRat (S.A l i j) : Bool)

/-- Whether the entry `(i, i)` is zero for all variables. -/
@[step_of SpectraShadow.impliedRows]
def SpectraShadow.step_isZero (S : SpectraShadow 𝕋 α) (i : Fin S.k) : Bool :=
  (ToRat.toRat (S.A₀ i i) = 0 ∧ ∀ l, ToRat.toRat (S.A l i i) = 0 : Bool)


-- =====================================  MAIN DEFINITION  ====================================== --

def SpectraShadow.impliedRows (S : SpectraShadow 𝕋 α) (H : HalfspaceRows 𝕋) : Bool :=
  let entries := List.finRange S.k
  (H.n = S.m : Bool) &&
    -- an inequality is a diagonal entry
    ((List.range H.b.size).all fun r => entries.any fun i =>
      S.step_isEntry i i (H.A.getD r #[]) (H.b.getD r zero) 1) &&
    -- an equality is an entry beside a zero of the diagonal, or two opposite diagonal entries
    (List.range H.be.size).all fun r =>
      let row := H.Ae.getD r #[]
      let b := H.be.getD r zero
      entries.any fun i => entries.any fun j =>
        S.step_isZero i && S.step_isEntry i j row b 1 ||
          S.step_isEntry i i row b 1 && S.step_isEntry j j row b (-1)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
