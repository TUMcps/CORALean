module

public import CORALean.Global.Float.Interfaces
public import CORALean.Specification.SyntaxTree.Definitions.SyntaxTreeFloat
public import CORALean.Specification.SyntaxTree.Operations.Basic
public import CORALean.Specification.SyntaxTree.Operations.PiFloat

@[expose] public section

/-!
# A node of a syntax tree, if its operand is in reach

The node of the operator `op` over the tree `t` where the conditions of its soundness theorem hold,
else none: the domain of the function and the range in which the series of `exp`, `sinh`, `cosh`,
`tanh` and the inverse functions are certified, `2^p / 2`, all compared exactly over the rationals;
`tan` only inside `(-π/2, π/2)`.

## Inputs
* `p` – tuning of the elementary functions
* `k` – tuning of `π` and of the Newton steps
* `steps` – Newton steps of the roots
* `op` – operator
* `t` – tree of the operand

## Output
* tree of the node, if certified
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The node of `op` over `t`, none where the conditions of its theorem are not certified. -/
def SyntaxTree.nodeFloat (p k steps : ℕ) (op : SyntaxTree.Unary) (t : Float.SyntaxTree 𝕋 n) :
    Option (Float.SyntaxTree 𝕋 n) :=
  let lo : ℚ := ToRat.toRat (t.value.inf 0)
  let hi : ℚ := ToRat.toRat (t.value.sup 0)
  let M : ℚ := 2 ^ p / 2
  let top (r : Float.SyntaxTree 𝕋 n) : ℚ := ToRat.toRat (r.value.sup 0)
  let keep (b : Float.SyntaxTree 𝕋 n → Bool) (r : Float.SyntaxTree 𝕋 n) :
      Option (Float.SyntaxTree 𝕋 n) := if b r then some r else none
  match op with
  | .power m => some (SyntaxTree.powerFloat steps m t)
  | .uminus => some (SyntaxTree.uminusFloat t)
  | .sin => some (SyntaxTree.sinFloat p k t)
  | .cos => some (SyntaxTree.cosFloat p k t)
  | .atan => some (SyntaxTree.atanFloat p k t)
  | .sqrt => keep (fun _ => 0 ≤ lo) (SyntaxTree.sqrtFloat p t)
  | .exp => keep (fun r => hi ≤ M && top r ≤ M) (SyntaxTree.expFloat p k t)
  | .log => keep (fun r => 1 ≤ lo && lo ≤ M && top r ≤ M) (SyntaxTree.logFloat p k t)
  -- the inverse functions inside their domain, the hyperbolic ones below the bound of the series
  | .asin => keep (fun _ => -1 ≤ lo && hi ≤ 1) (SyntaxTree.asinFloat p k t)
  | .acos => keep (fun _ => -1 ≤ lo && hi ≤ 1) (SyntaxTree.acosFloat p k t)
  | .sinh => keep (fun r => hi ≤ M && -lo ≤ M && 2 * top r + 1 ≤ M) (SyntaxTree.sinhFloat p k t)
  | .cosh => keep (fun r => hi ≤ M && -lo ≤ M && 2 * top r ≤ M) (SyntaxTree.coshFloat p k t)
  | .tanh => keep (fun r => hi ≤ M && top r < 1 && (1 + top r) / (1 - top r) ≤ M)
      (SyntaxTree.tanhFloat p k t)
  | .asinh => keep (fun r => (lo < 0 || 2 * lo + 1 ≤ M) && top r ≤ M &&
      -(ToRat.toRat (r.value.inf 0) : ℚ) ≤ M) (SyntaxTree.asinhFloat p k t)
  | .acosh => keep (fun r => 1 ≤ lo && 2 * lo ≤ M && top r ≤ M) (SyntaxTree.acoshFloat p k t)
  | .atanh => keep (fun r => (0 : ℚ) < ToRat.toRat (subDown one (t.value.sup 0)) &&
      (0 : ℚ) < ToRat.toRat (subDown one (neg (t.value.inf 0))) &&
      (lo < 0 || (1 + lo) / (1 - lo) ≤ M) && -1 < lo && hi < 1 && top r ≤ M)
      (SyntaxTree.atanhFloat p k t)
  | .tan =>
    let q := half (SyntaxTree.piFloat (𝕋 := 𝕋) p k).inf
    keep (fun _ => ltStrict (neg q) (t.value.inf 0) && ltStrict (t.value.sup 0) q &&
      ltStrict zero (cosDown p (t.value.inf 0)) && ltStrict zero (cosDown p (t.value.sup 0)))
      (SyntaxTree.tanFloat p k t)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
