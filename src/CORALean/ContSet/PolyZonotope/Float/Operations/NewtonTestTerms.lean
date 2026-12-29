module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fintype.Pi
public import CORALean.Global.StepOf

@[expose] public section

/-!
# A Newton test for polynomials, over the rationals

Krawczyk's test for a common zero of `K` polynomials in `N` variables near a candidate `a`: the `K`
variables `ind` are free within `r` of it, the others stay. The polynomials are lists of terms, a
coefficient beside its exponents. The slopes at the candidate are exact; how far they are off within
`r` is bounded term by term by `∏ (|aⱼ| + sⱼ)^eⱼ - ∏ |aⱼ|^eⱼ`. The candidate and the approximate
inverse `C` of the slopes are free, whoever proposed them.

## Inputs
* `F` – the polynomials, by their terms
* `a` – candidate
* `ind` – the variables that are free
* `C` – approximate inverse
* `r` – radius

## Output
* true when a common zero in the box `[-1, 1]ᴺ` is proved
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {N K : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The monomial with the exponents `e`. -/
@[step_of newtonTestTerms]
def newtonTestTerms.step_monomial (v : Fin N → ℚ) (e : Fin N → ℕ) : ℚ := ∏ j, v j ^ e j

/-- The exponents with one less of the variable `l`. -/
@[step_of newtonTestTerms]
def newtonTestTerms.step_down (e : Fin N → ℕ) (l : Fin N) : Fin N → ℕ :=
  fun j => if j = l then e j - 1 else e j

/-- The value of a polynomial. -/
@[step_of newtonTestTerms]
def newtonTestTerms.step_value (F : List ((Fin N → ℕ) × ℚ)) (v : Fin N → ℚ) : ℚ :=
  (F.map fun t => t.2 * step_monomial v t.1).sum

/-- Its derivative by the variable `l`. -/
@[step_of newtonTestTerms]
def newtonTestTerms.step_slope (F : List ((Fin N → ℕ) × ℚ)) (v : Fin N → ℚ) (l : Fin N) : ℚ :=
  (F.map fun t => t.2 * t.1 l * step_monomial v (step_down t.1 l)).sum

/-- How far the derivative is at most from that at `a`, for variables within `s` of it. -/
@[step_of newtonTestTerms]
def newtonTestTerms.step_spread (F : List ((Fin N → ℕ) × ℚ)) (a s : Fin N → ℚ) (l : Fin N) : ℚ :=
  (F.map fun t => |t.2| * t.1 l * (step_monomial (fun j => |a j| + s j) (step_down t.1 l) -
    step_monomial (fun j => |a j|) (step_down t.1 l))).sum

/-- The radius of a variable: `r` if it is free. -/
@[step_of newtonTestTerms]
def newtonTestTerms.step_radius (ind : Fin K → Fin N) (r : ℚ) (l : Fin N) : ℚ :=
  if ∃ j, ind j = l then r else 0

/-- The row sum of `|1 - C J|` over the box. -/
@[step_of newtonTestTerms]
def newtonTestTerms.step_residual (F : Fin K → List ((Fin N → ℕ) × ℚ)) (a : Fin N → ℚ)
    (ind : Fin K → Fin N) (C : Fin K → Fin K → ℚ) (r : ℚ) (i : Fin K) : ℚ :=
  ∑ j, (|(if i = j then 1 else 0) - ∑ k, C i k * step_slope (F k) a (ind j)| +
    ∑ k, |C i k| * step_spread (F k) a (step_radius ind r) (ind j))


-- =====================================  MAIN DEFINITION  ====================================== --

def newtonTestTerms (F : Fin K → List ((Fin N → ℕ) × ℚ)) (a : Fin N → ℚ) (ind : Fin K → Fin N)
    (C : Fin K → Fin K → ℚ) (r : ℚ) : Bool :=
  -- the free variables are distinct, and the box lies in the unit box
  (0 ≤ r ∧ (∀ i j, ind i = ind j → i = j) ∧
    (∀ l, |a l| + newtonTestTerms.step_radius ind r l ≤ 1) ∧
    ∀ i, newtonTestTerms.step_residual F a ind C r i < 1 ∧
      newtonTestTerms.step_residual F a ind C r i * r +
        |∑ k, C i k * newtonTestTerms.step_value (F k) a| ≤ r : Bool)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
