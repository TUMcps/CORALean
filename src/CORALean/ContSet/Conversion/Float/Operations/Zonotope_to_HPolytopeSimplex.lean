module

public import CORALean.ContSet.Conversion.Float.Operations.Zonotope_to_HPolytope
public import CORALean.Global.StepOf

@[expose] public section

/-!
# A simplex that contains a zonotope

CORA.cpp's `Zonotope::simplex`: `n + 1` halfspaces whose normals are the outer normals of a regular
simplex, each at the zonotope's support value. The normals are the rows of an orthonormal basis
that starts with the ones vector, by classical Gram-Schmidt on the axes, without its first vector,
transposed, negated and divided by their length. Containment holds for any normals, so their
rounding is harmless.

## Inputs
* `p` – Newton steps of the square roots
* `Z` – a zonotope

## Output
* the polytope of `n + 1` halfspaces
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The dot product, summed from the first entry. -/
@[step_of Zonotope.simplex]
def Zonotope.step_simplexDot (a b : Array 𝕋) : 𝕋 :=
  (a.zip b).foldl (fun s x => addUp s (mulUp x.1 x.2)) zero

/-- Classical Gram-Schmidt: `b` made orthogonal to the earlier vectors `Q`, then unit. -/
@[step_of Zonotope.simplex]
def Zonotope.step_simplexNext (p : ℕ) (Q : Array (Array 𝕋)) (b : Array 𝕋) : Array 𝕋 :=
  let v := Q.foldl (fun v q =>
    let r := Zonotope.step_simplexDot q b
    (v.zip q).map fun x => addDown x.1 (neg (mulUp r x.2))) b
  let norm := sqrtUp p (Zonotope.step_simplexDot v v)
  v.map fun x => divUp x norm

/-- The outer normals of a regular simplex: facet `j` is opposite to vertex `j`, which is column `j`
of the basis orthogonal to the ones vector. -/
@[step_of Zonotope.simplex]
def Zonotope.step_simplexNormals (p n : ℕ) : Array (Array 𝕋) :=
  -- the ones vector, then every axis but the first
  let B := (List.range (n + 1)).map fun j =>
    Array.ofFn fun i : Fin (n + 1) => if j = 0 ∨ i.val = j then (one : 𝕋) else zero
  let Q := B.foldl (fun Q b => Q.push (Zonotope.step_simplexNext p Q b)) #[]
  -- column `j`, away from the vertex and of unit length
  Array.ofFn fun j : Fin (n + 1) =>
    let col := Array.ofFn fun k : Fin n => (Q.getD (k.val + 1) #[]).getD j.val zero
    let norm := sqrtUp p (Zonotope.step_simplexDot col col)
    col.map fun x => divUp (neg x) norm


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The simplex of `n + 1` halfspaces around `Z`. -/
def Zonotope.simplex (p : ℕ) (Z : Zonotope (Vec 𝕋 n)) : HPolytope 𝕋 (Vec 𝕋 n) :=
  -- the normals computed once, then read
  let rows : Array (Array 𝕋) := Zonotope.step_simplexNormals p n
  Z.hPolytope (q := n + 1) fun j k => (rows.getD j.val #[]).getD k.val zero

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
