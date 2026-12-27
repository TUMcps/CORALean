module

public import CORALean.ContDynamics.LinearSys.Definitions.VerifyPolytope
public import CORALean.ContDynamics.LinearSys.Operations.VerifyTieRowsFloat
public import CORALean.Global.LinProg.Certify.Definitions.IndexedProgram
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-!
# `LinearSys.verifyGapProgramFloat`, the 1-norm distance of the inner approximation to a polytope

The rows and variables stand in CORA.cpp's order. What the program means over ℝ is
`LinearSys.verifyGapProgramFloat_meaning`.

## Inputs
* `Z` – float zonotope with a box, the output set of a step
* `ρ` – float radius of the ball of the inner approximation
* `P` – halfspaces of a specification

## Output
* the program; its variables are the slacks, the factors per copy and the point of the polytope
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {q : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `min Σ s` over `|z - x| ≤ s` for `z` in the inner approximation and `x` in the polytope. -/
def LinearSys.verifyGapProgramFloat (Z : LinearSys.VerifyZono 𝕋 q) (ρ : 𝕋)
    (P : LinearSys.VerifyPolytope 𝕋 q) : IndexedProgram 𝕋
      (Fin q ⊕ (Fin (LinearSys.verifyBallCopies q ρ) × Fin Z.generators.length) ⊕ Fin q) :=
  let gs := Z.generators.toArray
  { n := _,
    order := finSumFinEquiv.symm.trans <| Equiv.sumCongr (Equiv.refl _) <|
      finSumFinEquiv.symm.trans <| Equiv.sumCongr finProdFinEquiv.symm (Equiv.refl _),
    cost := Sum.elim (fun _ => one) (Sum.elim (fun _ => zero) fun _ => zero),
    -- `a'x ≤ b`, then `±(z - x) ≤ s` with `z = c - v₀ + G β₀`
    ineq := (P.rows.map fun ab =>
        (Sum.elim (fun _ => zero) (Sum.elim (fun _ => zero) fun k => ab.1 k), ab.2)) ++
      (List.finRange q).flatMap fun r => [one, neg one].map fun s =>
        (Sum.elim (fun k => if k = r then neg one else zero)
          (Sum.elim (fun i => if i.1.1 = 0 then mulUp s (gs[i.2] r) else zero)
            fun k => if k = r then neg s else zero),
          mulUp (neg s) (subUp (Z.c r) (LinearSys.verifyBallVertex ρ 0 r))),
    eq := (LinearSys.verifyTieRowsFloat Z ρ).map fun row =>
      (Sum.elim (fun _ => zero) (Sum.elim row.1 fun _ => zero), row.2),
    lower := Sum.elim (fun _ => some zero) (Sum.elim (fun _ => some (neg one)) fun _ => none),
    upper := Sum.elim (fun _ => none) (Sum.elim (fun _ => some one) fun _ => none) }

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
