module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.TaylorCoeffBoundsFloat
public import CORALean.ContDynamics.LinearSys.Operations.ExponentialRemainderFloat
public import CORALean.ContSet.Conversion.Float.Operations.Zonotope_to_Interval
public import CORALean.ContSet.Interval.Float.Operations.MatMul
public import CORALean.ContSet.Interval.Float.Operations.MatPlus
public import CORALean.ContSet.Interval.Float.Operations.MaterialiseMat
public import CORALean.ContSet.Interval.Float.Operations.Smul
public import CORALean.ContSet.Interval.Float.Operations.SumTermsMat
public import CORALean.ContSet.Zonotope.Float.Operations.MaterialiseMat
public import CORALean.ContSet.Zonotope.Float.Operations.OfEntryBoundsMat

@[expose] public section

/-!
# `MatExp.expmOneParam`, over a floating-point scalar

`Real.MatExp.expmOneParam` with its remainder, CORA's `expmOneParam`, [1, Thm. 1]: `e^{A r}` over a
matrix zonotope `A = C + β G` of ONE generator. The powers of `C + β G` are kept as polynomials in
`β`, so the orders of the series share the one parameter; the coefficient of `βˡ` summed over the
orders is one generator, halved for even `l` with the half added to the center. Every coefficient is
an interval matrix, which at exact arithmetic is a point; what the rounding leaves open, the
uncertainty of `C`'s error box and the remainder of the series go to the error box. No set where
the matrix zonotope has another number of generators, or the remainder has no bound.

## Inputs
* `M` – matrix zonotope of the system, one generator
* `r` – step length
* `η` – Taylor order

## Output
* matrix zonotope of `η` generators holding `e^{A r}` for every `A`, or none

## References

* [1] [M. Althoff and J. M. Dolan. "Reachability Computation of Low-Order Models for the Safety
      Verification of High-Order Road Vehicle Models". 2012 American Control Conference (ACC),
      2012.](../../../../../../references/2012/althoff-acc-low-order-models.md)
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The coefficients of `β⁰, …, β^{i+1}` in the next power from those of the power before:
`P[l-1] G + P[l] C`. -/
@[step_of MatExp.expmOneParam]
def MatExp.step_nextPower (C G : Interval (Mat 𝕋 n n)) (P : List (Interval (Mat 𝕋 n n))) :
    List (Interval (Mat 𝕋 n n)) :=
  let O : Interval (Mat 𝕋 n n) := Interval.point fun _ _ => zero
  (List.range (P.length + 1)).map fun l =>
    let PC := Interval.matMul (P.getD l O) C
    (if l = 0 then PC
      else Interval.matPlus (Interval.matMul (P.getD (l - 1) O) G) PC).materialiseMat

/-- The coefficients of the powers `0, …, η` of `C + β G`. -/
@[step_of MatExp.expmOneParam]
def MatExp.step_powers (C G : Interval (Mat 𝕋 n n)) : ℕ → List (List (Interval (Mat 𝕋 n n)))
  | 0 => [[Interval.point (diagonalBlock fun _ => one)]]
  | i + 1 =>
    let Ps := MatExp.step_powers C G i
    Ps ++ [MatExp.step_nextPower C G (Ps.getD i [])]

/-- The coefficient of `βˡ` in the series: `∑ᵢ rⁱ/i! Pᵢ[l]` over the orders `l, …, η`. -/
@[step_of MatExp.expmOneParam]
def MatExp.step_seriesCoefficient (r : 𝕋) (η : ℕ) (Ps : List (List (Interval (Mat 𝕋 n n))))
    (l : ℕ) : Interval (Mat 𝕋 n n) :=
  let O : Interval (Mat 𝕋 n n) := Interval.point fun _ _ => zero
  Interval.sumTermsMat (fun k =>
    let w := MatExp.taylorCoeffBounds r (l + k)
    Interval.smul w.inf w.sup ((Ps.getD (l + k) []).getD l O)) (η + 1 - l)

/-- The Taylor sum: `v₀` and half of every even coefficient as the center, the odd coefficients and
the halves as generators, the remainder `E` in the box. -/
@[step_of MatExp.expmOneParam]
def MatExp.step_oneParamZonotope (v : ℕ → Interval (Mat 𝕋 n n)) (η : ℕ)
    (E : Interval (Mat 𝕋 n n)) : Zonotope (Mat 𝕋 n n) :=
  let halfV := fun l => Interval.smul (half one) (half one) (v l)
  let c := Interval.matPlus (v 0) (Interval.sumTermsMat (fun l => halfV (2 * (l + 1))) (η / 2))
  let g := fun j : Fin η => if Odd (j.val + 1) then v (j.val + 1) else halfV (j.val + 1)
  Zonotope.ofEntryBoundsMat c.inf c.sup (fun j => (g j).inf) (fun j => (g j).sup) E


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The series in the one parameter with its remainder in the box. -/
def MatExp.expmOneParam (M : Zonotope (Mat 𝕋 n n)) (r : 𝕋) (η : ℕ) :
    Option (Zonotope (Mat 𝕋 n n)) :=
  if h : M.h = 1 then do
    let C := (Interval.matPlus (Interval.point M.c) M.I_error).materialiseMat
    let G := Interval.point (M.G ⟨0, by omega⟩)
    let Ps := MatExp.step_powers C G η                                      -- (C + β G)ⁱ
    let vs := (List.range (η + 1)).map (MatExp.step_seriesCoefficient r η Ps)  -- by powers of β
    let E ← MatExp.exponentialRemainder                                  -- the remainder
      (Interval.smul r r M.matInterval).materialiseMat η
    pure (MatExp.step_oneParamZonotope
      (fun l => vs.getD l (Interval.point fun _ _ => zero)) η E).materialiseMat
  else none

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
