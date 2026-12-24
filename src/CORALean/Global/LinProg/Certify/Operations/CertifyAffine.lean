module

public import CORALean.Global.LinProg.Certify.Operations.CertifyExact
public import CORALean.Global.StepOf

@[expose] public section

/-!
# Certified ranges of an affine function over a program's points

The functions `dᵀ(c + Gx)` of a constrained zonotope over its factor program: the solver gets the
cost `Gᵀd` summed in the scalar, as CORA.cpp sums it, and the check (`certifyExact`) takes `Gᵀd`
and the offset `dᵀc` exactly. A bound is therefore rounded once, outward; adding a rounded offset to
a certified bound of a rounded cost would prove nothing.

## Inputs
* `lp` – the program of the variables `x`
* `G` – the matrix, a row per entry of `c`
* `c` – the offset vector
* `directions` – the directions `d`

## Output
* each direction with its certificate, or the error the solver raises
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]

namespace LinProg


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The cost the solver is handed for the direction `d`: `Gᵀd`, summed over the rows in the
scalar. Only a proposal. -/
@[step_of certifyAffine]
def step_hintCost (G : Array (Array 𝕋)) (d : Array 𝕋) (rows n : ℕ) : Array 𝕋 :=
  (List.range n).toArray.map fun j => (List.range rows).foldl (fun f i =>
    addUp f (mulUp (d.getD i zero) ((G.getD i #[]).getD j zero))) zero

/-- `(Gᵀd)ⱼ = Σᵢ dᵢ Gᵢⱼ`, exactly. -/
@[step_of certifyAffine]
def step_affineCost (G : Array (Array 𝕋)) (d : Array 𝕋) (rows j : ℕ) : ℚ :=
  ∑ i : Fin rows, ToRat.toRat (d.getD i zero) * ToRat.toRat ((G.getD i #[]).getD j zero)

/-- `dᵀc`, exactly. -/
@[step_of certifyAffine]
def step_affineOffset (c d : Array 𝕋) : ℚ :=
  ∑ i : Fin c.size, ToRat.toRat (d.getD i zero) * ToRat.toRat (c.getD i zero)


/-- The program a function without variables is checked over: one variable fixed at `0`. -/
@[step_of certifyAffine]
def step_constantProgram : LinProg 𝕋 :=
  { n := 1, f := #[], Aineq := #[], bineq := #[], Aeq := #[], beq := #[], lb := #[zero],
    ub := #[zero] }


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The functions `dᵀ(c + Gx)` of the directions over the program's points, checked: the directions
with their certificates. -/
def certifyAffine (lp : LinProg 𝕋) (G : Array (Array 𝕋)) (c : Array 𝕋)
    (directions : List (Array 𝕋)) :
    Except String (List (Array 𝕋 × LinProgCertificate 𝕋)) := do
  -- without variables only the lower bound `dᵀc`, as CORA.cpp's certificate
  if lp.n = 0 then
    let qs ← (step_constantProgram : LinProg 𝕋).certifyExact
      (directions.map fun d => (#[], (fun _ => 0), step_affineOffset c d))
    return directions.zip (qs.map fun q => ⟨q.2.lower, none, none, false⟩)
  -- the hint, the exact cost and the exact offset of every direction
  let qs ← lp.certifyExact (directions.map fun d =>
    (step_hintCost G d c.size lp.n, step_affineCost G d c.size, step_affineOffset c d))
  -- the directions in place of the costs
  pure (directions.zip (qs.map (·.2)))

end LinProg

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
