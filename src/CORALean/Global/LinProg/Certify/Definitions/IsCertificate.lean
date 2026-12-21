module

public import CORALean.Global.LinProg.Certify.Definitions.Basic
public import CORALean.Global.LinProg.Certify.Definitions.Feasible

@[expose] public section

/-!
# What a certificate of one cost claims

`LinProg.certify` answers each cost with a `LinProgCertificate`, and this is what each of its
fields claims: `lower` bounds the cost below on the feasible set, `point` is a feasible point with
`n` entries, `upper` bounds the cost of a feasible point above, and `empty` says the feasible set is
empty. An absent field claims nothing.

## Inputs
* `lp` – the program
* `c` – the cost, `n` entries or none
* `q` – the certificate

## Output
* the claims, as one proposition
-/

-- Authors:       Claude Opus 5.5
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

namespace LinProg

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The claims of the certificate `q` of the cost `c`. -/
def IsCertificate (lp : LinProg 𝕋) (c : Array 𝕋) (q : LinProgCertificate 𝕋) : Prop :=
  (∀ v, q.lower = some v → ∀ x ∈ lp.Feasible, toReal v ≤ costOf c x) ∧
  (∀ p, q.point = some p →
    p.size = lp.n ∧ (fun j : Fin lp.n => toReal (p.getD j zero)) ∈ lp.Feasible) ∧
  (∀ u, q.upper = some u → ∃ x ∈ lp.Feasible, costOf c x ≤ toReal u) ∧
  (q.empty = true → lp.Feasible = ∅)

end LinProg

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
