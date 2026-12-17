module

public import CORALean.Global.Float.Interfaces
public import CORALean.Global.Float.RatUp
public import CORALean.Specification.STL.Definitions.Tree

@[expose] public section

/-!
# The windows on multiples of a time step, at float

CORA.cpp's `priv_scale_time(phi, dt, unit)`, behind `consistentTimeStep` (`unit = dt`) and
`sampledTime` (`unit = 1`): every bound is counted in steps, `(1 / dt) * t` rounded to nearest. A
window whose bounds are whole numbers of steps up to `tol` (CORA.cpp's `kStepMultiple`) keeps
them, rounded; otherwise until and finally shrink to the multiples inside (false if none is
left), release and globally grow to those outside. A next on a multiple stays a next, one between
two becomes a globally over both. The bounds times `unit` are rounded to nearest; `std::round`,
`std::floor` and `std::ceil` are exact, through `ToRat`.

## Inputs
* `tol` – the tolerance of a whole number of steps
* `dt` – time step
* `unit` – the time of one step in the result

## Output
* the formula with its windows on multiples of the step
-/

-- Authors:       Claude Opus 5.5
-- Written:       17-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ExactLe 𝕋] [ToRat 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `priv_scale_time(phi, dt, unit)` of CORA.cpp. -/
def STL.Tree.scaleTimeFloat (tol dt unit : 𝕋) : STL.Tree 𝕋 𝕋 n → STL.Tree 𝕋 𝕋 n :=
  -- the integers as floats, and C++'s round (half away from zero), floor and ceil
  let int (k : ℤ) : 𝕋 := if 0 ≤ k then ratUp (k : ℚ) else neg (ratUp ((-k : ℤ) : ℚ))
  let rnd (v : 𝕋) : ℤ :=
    let q := ToRat.toRat v
    if 0 ≤ q then ⌊q + 1 / 2⌋ else -⌊-q + 1 / 2⌋
  let flr (v : 𝕋) : ℤ := ⌊ToRat.toRat v⌋
  let cl (v : 𝕋) : ℤ := ⌈ToRat.toRat v⌉
  -- a bound in steps, and whether it is a whole number of them
  let steps (t : 𝕋) : 𝕋 := mulUp (divUp one dt) t
  let whole (v : 𝕋) : Bool := |(rnd v : ℚ) - ToRat.toRat v| ≤ ToRat.toRat tol
  let onStep (k : ℤ) : 𝕋 := mulUp (int k) unit
  -- the window: rounded on multiples, else shrunk (inward) or grown
  let window (a b : 𝕋) (inward : Bool) : 𝕋 × 𝕋 :=
    let f := steps a
    let t := steps b
    if whole f && whole t then (onStep (rnd f), onStep (rnd t))
    else if inward then (onStep (cl f), onStep (flr t)) else (onStep (flr f), onStep (cl t))
  let empty (w : 𝕋 × 𝕋) : Bool := !ExactLe.le w.1 w.2
  let rec go : STL.Tree 𝕋 𝕋 n → STL.Tree 𝕋 𝕋 n
    | .not φ => .not (go φ)
    | .and φ ψ => .and (go φ) (go ψ)
    | .or φ ψ => .or (go φ) (go ψ)
    -- a next on a multiple stays a next; between two it becomes a globally over both
    | .next a φ =>
      let f := steps a
      if whole f then .next (onStep (rnd f)) (go φ)
      else .globally (onStep (flr f)) (onStep (cl f)) (go φ)
    -- until and finally shrink, false without a multiple inside; release and globally grow
    | .until a b φ ψ =>
      let w := window a b true
      if empty w then .ff else .until w.1 w.2 (go φ) (go ψ)
    | .finally a b φ =>
      let w := window a b true
      if empty w then .ff else .finally w.1 w.2 (go φ)
    | .release a b φ ψ => let w := window a b false; .release w.1 w.2 (go φ) (go ψ)
    | .globally a b φ => let w := window a b false; .globally w.1 w.2 (go φ)
    | φ => φ
  go

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
