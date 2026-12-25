module

public import CORALean.ContSet.HPolytope.Float.Operations.Basic
public import CORALean.Global.LinProg.Simplex

@[expose] public section

/-!
# Two halfspace polytopes share no point

A Farkas certificate over the rows of both, checked in ℚ: weights `y ≥ 0` with `yᵀ A = 0` and
`yᵀ b < 0`, proposed by the exact simplex on the margin program. CORA.cpp's
`Polytope::is_intersecting` decides the same program in floats.

## Inputs
* `P₁` – first polytope
* `P₂` – second polytope

## Output
* `true` certifies that they share no point; `false` claims nothing, and it is the answer for a
  polytope with slacks or an error box
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       25-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The rows in ℚ, exactly: `A`, `Ae`, `-Ae`. -/
@[step_of HPolytope.isDisjointHPolytope]
def HPolytope.step_farkasRows (P : HPolytope 𝕋 (Vec 𝕋 n)) :
    Fin (P.m + (P.me + P.me)) → Fin n → ℚ :=
  Fin.append (fun i j => ToRat.toRat (P.A i j))
    (Fin.append (fun i j => ToRat.toRat (P.Ae i j)) fun i j => -ToRat.toRat (P.Ae i j))

/-- The right-hand sides matching `step_farkasRows`. -/
@[step_of HPolytope.isDisjointHPolytope]
def HPolytope.step_farkasRhs (P : HPolytope 𝕋 (Vec 𝕋 n)) : Fin (P.m + (P.me + P.me)) → ℚ :=
  Fin.append (fun i => ToRat.toRat (P.b i))
    (Fin.append (fun i => ToRat.toRat (P.be i)) fun i => -ToRat.toRat (P.be i))

/-- Whether the simplex's weights certify that `A x ≤ b` has no solution. -/
@[step_of HPolytope.isDisjointHPolytope]
def HPolytope.step_farkas {k : ℕ} (A : Fin k → Fin n → ℚ) (b : Fin k → ℚ) : Bool :=
  -- the margin program: maximise `t`, the last variable, over `A x + t ≤ b` and `t ≤ 1`
  let lp : Fin (k + 1) → Fin (n + 1) → ℚ :=
    Fin.snoc (fun i => Fin.snoc (A i) 1) (Fin.snoc (fun _ => 0) 1)
  match dualCandidate (64 * (k + n + 2)) lp (Fin.snoc b 1) (Fin.snoc (fun _ => 0) 1) with
  | none => false
  | some w =>
    -- the weights of the rows, checked exactly
    let y : Fin k → ℚ := fun i => w i.castSucc
    (decide (∀ i, 0 ≤ y i) && decide (∀ j, ∑ i, y i * A i j = 0))
      && decide (∑ i, y i * b i < 0)


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `true` certifies that `P₁` and `P₂` share no point. -/
def HPolytope.isDisjointHPolytope (P₁ P₂ : HPolytope 𝕋 (Vec 𝕋 n)) : Bool :=
  P₁.isErrFree && P₂.isErrFree &&
    HPolytope.step_farkas (Fin.append P₁.step_farkasRows P₂.step_farkasRows)
      (Fin.append P₁.step_farkasRhs P₂.step_farkasRhs)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
