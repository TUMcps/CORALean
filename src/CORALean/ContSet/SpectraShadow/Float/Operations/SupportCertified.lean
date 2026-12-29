module

public import CORALean.ContSet.SpectraShadow.Float.Operations.DualCertificate
public import CORALean.ContSet.SpectraShadow.Float.Operations.ImpliedRows
public import CORALean.Global.LinProg.Certify.Operations.CertifyAffine
public import CORALean.Global.LinProg.Certify.Operations.OfHalfspaces

@[expose] public section

/-!
# The support function of a shadow, certified

CORA.cpp's `SpectraShadow::support_function` while its programs are checked. Where the inequality
splits into linear rows: the linear program over the rows, its bound checked and rounded once
(`LinProg.certifyAffine`); the caller hands the rows over, they need only follow from the
inequality. With semidefinite blocks: what the dual matrix of the caller proves
(`dualCertificate`).

## Inputs
* `S` – spectrahedral shadow
* `H` – the rows of its inequality
* `Y` – the dual matrix for the direction, none to go by the rows
* `d` – direction

## Output
* the certificate of the least value of `-dᵀx`, whose negated lower bound is the support function,
  or an error
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   29-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def SpectraShadow.supportCertified (S : SpectraShadow 𝕋 (Vec 𝕋 n)) (H : HalfspaceRows 𝕋)
    (Y : Option (Array (Array ℚ))) (d : Vec 𝕋 n) : Except String (LinProgCertificate 𝕋) := do
  if let some Y := Y then return S.dualCertificate Y d
  if !S.impliedRows H || S.m = 0 then throw "the rows are not those of the inequality"
  -- the generators, a row per dimension
  let G := Array.ofFn fun i => Array.ofFn fun l => S.G l i
  match ← (LinProg.ofHalfspaces H #[] #[]).certifyAffine G (Array.ofFn S.c)
      [Array.ofFn (-d)] with
  | q :: _ => pure q.2
  | [] => throw "no answer"

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
