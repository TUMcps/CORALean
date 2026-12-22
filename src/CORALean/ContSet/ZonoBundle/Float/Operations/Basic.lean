module

public import CORALean.ContSet.ZonoBundle.Float.ZonoBundle
public import CORALean.ContSet.Zonotope.Float.Operations.Basic
public import CORALean.ContSet.Zonotope.Float.Operations.Materialise

@[expose] public section

/-!
# `ContSet/ZonoBundle/Float/Operations`: small declarations

One section per declaration, at most five code lines each; alphabetical, after the
sections each one uses (CONTRIBUTING, "Small declarations").
-/


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --


namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ====================================  `ZonoBundle.empty`  ==================================== --
-- Authors:       Claude Opus 5.5
-- Written:       02-October-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The bundle of the points `0` and `e₀`, for `0 < n`, as over ℝ: two point zonotopes
whose intersection is empty. The second center is `one` in the first coordinate
and `zero` elsewhere. -/
def ZonoBundle.empty (n : ℕ) (hn : 0 < n) : ZonoBundle (Vec 𝕋 n) :=
  ⟨2, ![Zonotope.origin n, Zonotope.point fun i => if i = ⟨0, hn⟩ then one else zero]⟩


-- ===================================  `ZonoBundle.ofList`  ==================================== --
-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The bundle with the zonotopes `Zs` as its members, in order, each stored. -/
def ZonoBundle.ofList (Zs : List (Zonotope (Vec 𝕋 n))) : ZonoBundle (Vec 𝕋 n) :=
  let a := (Zs.map Zonotope.materialise).toArray
  ⟨a.size, fun i => a[i]⟩


-- ===================================  `ZonoBundle.origin`  ==================================== --
-- Authors:       Claude Opus 5.5
-- Written:       02-October-2026
-- Last update:   ---
-- Reviewed:      ---

/-- A bundle of the one zonotope `Zonotope.origin`, as in CORA. -/
def ZonoBundle.origin (n : ℕ) : ZonoBundle (Vec 𝕋 n) := ⟨1, fun _ => Zonotope.origin n⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
