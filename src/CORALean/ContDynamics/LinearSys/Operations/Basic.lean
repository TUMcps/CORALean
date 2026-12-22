module

public import CORALean.Global.Float.FloatOps

@[expose] public section

/-!
# `ContDynamics/LinearSys/Operations`: small declarations

Girard's metric, by which the reductions of the input's solution rank its generators.

One section per declaration, at most five code lines each; alphabetical, after the
sections each one uses (CONTRIBUTING, "Small declarations").
-/


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- ==============================  `LinearSys.verifyGirardFloat`  =============================== --
-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- Girard's metric `Σᵢ |gᵢ| - maxᵢ |gᵢ|`, both folds from the first entry. -/
def LinearSys.verifyGirardFloat (g : Vec 𝕋 n) : 𝕋 :=
  subUp ((List.finRange n).foldl (fun acc i => addUp acc (absolute (g i))) zero)
    ((List.finRange n).foldl (fun acc i => maximum acc (absolute (g i))) zero)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
