module

public import CORALean.ContDynamics.NonlinearSys.Definitions.DynExpr
public import CORALean.Global.Float.SoundFloatArithmetic

@[expose] public section

/-!
# Deciding whether a dynamics tree lies in the proved fragment

`DynExpr.IsSmooth` as a computation, for the oracle to decide which trees its guarantee covers:
the same nodes, exp only where the scalar brings its own, and a power `k ≥ 0` whose coefficients
`j ≤ k` read back exactly (`toRat (nsmulUp j 1) = j`, `ToRat` agreeing with `toReal`).

## Inputs
* `n` – the number of states
* `m` – the number of inputs

## Output
* whether the tree lies in the fragment
-/

-- Authors:       Claude Opus 5.5
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Whether the tree lies in the fragment the model is proved on. -/
def DynExpr.isSmoothCheck (n m : ℕ) : DynExpr 𝕋 → Bool
  | .zero | .one | .const _ => true
  | .x i => i < n
  | .u j => j < m
  | .add a b | .sub a b | .mul a b => isSmoothCheck n m a && isSmoothCheck n m b
  | .neg a | .sin a | .cos a => isSmoothCheck n m a
  | .exp a => (elemOverride (𝕋 := 𝕋)).isSome && isSmoothCheck n m a
  | .pow a k =>
    (0 ≤ k : Bool) && (List.range (k.toNat + 1)).all
      (fun j => ToRat.toRat (nsmulUp j (FloatOps.one : 𝕋)) == (j : ℚ)) && isSmoothCheck n m a
  | .div _ _ | .sqrt _ | .log _ | .tan _ | .atan _ => false

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
