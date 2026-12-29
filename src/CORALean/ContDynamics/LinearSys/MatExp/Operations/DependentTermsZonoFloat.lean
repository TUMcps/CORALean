module

public import CORALean.ContSet.Zonotope.Float.Operations.MaterialiseMat
public import CORALean.ContSet.Interval.Float.Operations.MaterialiseMat
public import CORALean.ContSet.Conversion.Float.Operations.Zonotope_to_Interval
public import CORALean.ContSet.Interval.Float.Operations.MatMul
public import CORALean.ContSet.Interval.Float.Operations.MatPlus
public import CORALean.ContSet.Interval.Float.Operations.Smul
public import CORALean.ContSet.Zonotope.Float.Operations.OfEntryBoundsMat
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.Basic
public import CORALean.Global.StepOf

@[expose] public section

/-!
# The dependent terms of a matrix zonotope, rounded outward

CORA's `dependentTerms`: the square of `r M` and the sum `1 + r M + (r M)²/2`, each evaluated in the
parameters `β` of the matrix zonotope once, so that `βᵢ²` ranges over `[0, 1]` and the pairs `βᵢ βⱼ`
are joined. The generators are the products with the center, the halved squares and the pairs
`i < j` row by row. Every number is a pair of directed bounds whose gap goes to the error box; at
nearest it is CORA.cpp's arithmetic. `dependentTermsMatZonoFloat` rounds one way only.

## Inputs
* `M` – matrix zonotope
* `r` – step

## Output
* the matrix zonotopes of the square and of the sum
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The product of two point matrices, both bounds. -/
@[step_of MatExp.dependentTermsZonoFloat]
def MatExp.step_product (A B : Mat 𝕋 n n) : Interval (Mat 𝕋 n n) :=
  (⟨matMulDown A B, matMulUp A B⟩ : Interval (Mat 𝕋 n n)).materialiseMat

/-- Half of both bounds, exact. -/
@[step_of MatExp.dependentTermsZonoFloat]
def MatExp.step_halve (I : Interval (Mat 𝕋 n n)) : Interval (Mat 𝕋 n n) :=
  ⟨fun i j => half (I.inf i j), fun i j => half (I.sup i j)⟩

/-- The matrix zonotope of a center and generators given by their bounds, and a box. -/
@[step_of MatExp.dependentTermsZonoFloat]
def MatExp.step_ofBounds {h : ℕ} (c : Interval (Mat 𝕋 n n)) (G : Fin h → Interval (Mat 𝕋 n n))
    (E : Interval (Mat 𝕋 n n)) : Zonotope (Mat 𝕋 n n) :=
  let c := c.materialiseMat
  let G := Vector.ofFn fun k => (G k).materialiseMat
  (Zonotope.ofEntryBoundsMat c.inf c.sup (fun k => (G.get k).inf) (fun k => (G.get k).sup)
    E).materialiseMat


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `(r M)²` and `1 + r M + (r M)²/2` of a matrix zonotope. -/
def MatExp.dependentTermsZonoFloat (M : Zonotope (Mat 𝕋 n n)) (r : 𝕋) :
    Zonotope (Mat 𝕋 n n) × Zonotope (Mat 𝕋 n n) :=
  let r2 := (mulDown r r, mulUp r r)
  let scale := Interval.smul (m := n) (n := n) r2.1 r2.2
  -- 1. the squares of the generators, and the center `r² C² + r² (Σᵢ Gᵢ²)/2`
  let squares := Vector.ofFn fun i => MatExp.step_product (M.G i) (M.G i)
  let sum : Interval (Mat 𝕋 n n) := ⟨fun a b => sumDown fun i => (squares.get i).inf a b,
    fun a b => sumUp fun i => (squares.get i).sup a b⟩
  let center := (Interval.matPlus (scale (MatExp.step_product M.c M.c))
    (scale (MatExp.step_halve sum))).materialiseMat
  -- 2. the generators: with the center, the halved squares, the pairs
  let linear := Vector.ofFn fun i => (scale (Interval.matPlus (MatExp.step_product M.c (M.G i))
    (MatExp.step_product (M.G i) M.c))).materialiseMat
  let diag := fun i => scale (MatExp.step_halve (squares.get i))
  let pairs := MatExp.orderedPairs M.h
  let mixed := fun k : Fin pairs.length => scale (Interval.matPlus
    (MatExp.step_product (M.G pairs[k].1) (M.G pairs[k].2))
    (MatExp.step_product (M.G pairs[k].2) (M.G pairs[k].1)))
  let gens := Vector.ofFn fun k =>
    (Fin.append (Fin.append linear.get diag) mixed k).materialiseMat
  -- 3. what the error box `E` of `M` adds to the square: `E M + N E`, `N` without the box
  let N := ({ M with I_error := Interval.point fun _ _ => zero } : Zonotope (Mat 𝕋 n n))
  let box := (scale (Interval.matPlus (Interval.matMul M.I_error M.matInterval)
    (Interval.matMul N.matInterval M.I_error))).materialiseMat
  -- 4. the sum: half the square, `r M` in the center and the first generators
  let one' : Interval (Mat 𝕋 n n) := Interval.point fun i j => if i = j then one else zero
  let rG := fun G : Mat 𝕋 n n => Interval.smul r r (Interval.point G)
  let sumGens := fun k => Interval.matPlus (MatExp.step_halve (gens.get k))
    (Fin.append (Fin.append (fun i => rG (M.G i)) fun _ : Fin M.h => rG fun _ _ => zero)
      (fun _ : Fin pairs.length => rG fun _ _ => zero) k)
  (MatExp.step_ofBounds center gens.get box,
    MatExp.step_ofBounds
      (Interval.matPlus (Interval.matPlus one' (rG M.c)) (MatExp.step_halve center)) sumGens
      (Interval.matPlus (Interval.smul r r M.I_error) (MatExp.step_halve box)))

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
