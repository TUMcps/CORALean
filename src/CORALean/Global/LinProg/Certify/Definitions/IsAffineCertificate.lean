module

public import CORALean.Global.LinProg.Certify.Definitions.Basic
public import CORALean.Global.LinProg.Certify.Definitions.Feasible

@[expose] public section

/-!
# What a certificate of an affine function claims

`LinProg.certifyAffine` answers each direction with a `LinProgCertificate` of `dᵀ(c + Gx)`, and
this is what its fields claim, for any function `F` of the program's variables: `lower` bounds `F`
below on the feasible set, `point` is a feasible point with `n` entries, `upper` bounds `F` of a
feasible point above, and `empty` says the feasible set is empty. An absent field claims nothing.

## Inputs
* `lp` – the program
* `F` – the function
* `q` – the certificate

## Output
* the claims, as one proposition
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

namespace LinProg

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The claims of the certificate `q` of the function `F`. -/
def IsAffineCertificate (lp : LinProg 𝕋) (F : (Fin lp.n → ℝ) → ℝ) (q : LinProgCertificate 𝕋) :
    Prop :=
  (∀ v, q.lower = some v → ∀ x ∈ lp.Feasible, toReal v ≤ F x) ∧
  (∀ p, q.point = some p →
    p.size = lp.n ∧ (fun j : Fin lp.n => toReal (p.getD j zero)) ∈ lp.Feasible) ∧
  (∀ u, q.upper = some u → ∃ x ∈ lp.Feasible, F x ≤ toReal u) ∧
  (q.empty = true → lp.Feasible = ∅)

end LinProg

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
