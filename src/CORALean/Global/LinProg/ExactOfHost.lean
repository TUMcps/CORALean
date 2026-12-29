module

public import CORALean.Global.LinProg.ExactConZonotope
public import CORALean.Global.LinProg.HostConZonotope
public import CORALean.Global.Float.Interfaces

@[expose] public section

/-!
# Stored values as rational data

A constrained zonotope of the host read exactly, and a bundle of zonotopes as one constrained
zonotope: the factors of all members, the points of the first one, and for each further one the rows
`G₁ x₁ - Gₖ xₖ = cₖ - c₁` that make their points agree. The difference of the centers is exact,
where CORA.cpp's stored one is rounded.

## Inputs
* `Z` – the set; for a bundle, its members

## Output
* the rational data
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The stored values read exactly. -/
def HostConZonotope.exact (Z : HostConZonotope 𝕋) : ExactConZonotope :=
  { n := Z.n, m := Z.m, c := Z.c.map ToRat.toRat, G := Z.G.map (·.map ToRat.toRat)
    A := Z.A.map (·.map ToRat.toRat), b := Z.b.map ToRat.toRat }

/-- The members of a bundle, zonotopes of `n` dimensions without constraints, as one set. -/
def HostConZonotope.exactBundle (n : ℕ) (Zs : Array (HostConZonotope 𝕋)) : ExactConZonotope :=
  let member := fun k => (Zs.getD k ⟨n, 0, #[], #[], #[], #[]⟩).exact
  -- the first factor of every member, and the row `i` of member `k` in the factors of all
  let first := fun k => ((List.range k).map fun l => (member l).m).sum
  let m := first Zs.size
  let row := fun (k i : ℕ) (s : ℚ) => (List.range m).toArray.map fun j =>
    if first k ≤ j ∧ j < first (k + 1) then s * ExactConZonotope.entry (member k).G i (j - first k)
    else 0
  let pairs := (List.range (Zs.size - 1)).flatMap fun k => (List.range n).map fun i => (k + 1, i)
  -- the first member's points, equal to those of every other one
  { n, m, c := (member 0).c, G := (List.range n).toArray.map fun i => row 0 i 1
    A := (pairs.map fun p => Array.zipWith (· + ·) (row 0 p.2 1) (row p.1 p.2 (-1))).toArray
    b := (pairs.map fun p => (member p.1).c.getD p.2 0 - (member 0).c.getD p.2 0).toArray }

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
