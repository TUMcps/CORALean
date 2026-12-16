module

public import CORALean.ContDynamics.LinearSys.Operations.ExponentialRemainderFloat
public import CORALean.ContSet.Zonotope.Float.Instances
public import CORALean.ContSet.Conversion.Float.Operations.Zonotope_to_Interval

@[expose] public section

/-!
# CORA.cpp's series of a matrix zonotope with one generator, in floats

CORA.cpp's `expm_one_param` (CORA's `expmOneParam.m`) for `M(b) = C + b G`, every operation in
its order, so that a run at the round-to-nearest scalar is CORA.cpp's bit for bit: the coefficient
matrices of `b^i` in `M(b)^k` from the products with `G` and `C`, the sums of `r^k/k! M(b)^k` over
the orders with the leading term of each `b^l` (halved for even `l`, the half going to the
center), the powers `(rM)^k`, the input terms for `u(b) = c + b g`, and the remainder box of the
interval matrix around `A r`. The step's powers `r^k` and their weights `r^k/k!` are inputs.

## Inputs
* `C` – center of the matrix zonotope
* `G` – its generator
* `r` – the step
* `N` – the order of the series
* `rp` – the powers `r^k`, `k = 1` to `N`
* `fk` – the weights `r^k/k!`, `k = 1` to `N`
* `inp` – the input `c + b g`, none for no input

## Output
* the enclosure, the remainder, the powers and the input terms
-/

-- Authors:       Claude Sonnet 5.5
-- Written:       17-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

namespace MatExp

/-- The matrix product, each entry summed from the last term: `a₀b₀ + (a₁b₁ + (… + 0))`. -/
@[step_of MatExp.expmOneParamSeriesFloat]
def step_productFloat {m p : ℕ} (A : Mat 𝕋 n m) (B : Mat 𝕋 m p) : Mat 𝕋 n p := fun i j =>
  (List.finRange m).foldr (fun q acc => addUp (mulUp (A i q) (B q j)) acc) zero

/-- The sum of two matrices. -/
@[step_of MatExp.expmOneParamSeriesFloat]
def step_sumFloat {p : ℕ} (A B : Mat 𝕋 n p) : Mat 𝕋 n p := fun i j => addUp (A i j) (B i j)

/-- The matrix scaled entry by entry. -/
@[step_of MatExp.expmOneParamSeriesFloat]
def step_scaleFloat {p : ℕ} (A : Mat 𝕋 n p) (s : 𝕋) : Mat 𝕋 n p := fun i j => mulUp (A i j) s

/-- The coefficient of `b^i` in the next power from the previous power's coefficients `prev`:
`prev[i-1] G + prev[i] C`, the first term first. -/
@[step_of MatExp.expmOneParamSeriesFloat]
def step_nextFloat {p : ℕ} (prev : List (Mat 𝕋 n n)) (G C : Mat 𝕋 n p) (i : ℕ) : Mat 𝕋 n p :=
  let withG := if i ≥ 1 then (prev[i - 1]?).map (fun T => step_productFloat T G) else none
  let withC := if i < prev.length then (prev[i]?).map (fun T => step_productFloat T C) else none
  match withG, withC with
  | some x, some y => step_sumFloat x y
  | some x, none => x
  | none, some y => y
  | none, none => fun _ _ => zero

/-- The coefficients `T[k][i]` of `b^i` in `M(b)^k`, `k = 0` to `N`, `T[0] = I`. -/
@[step_of MatExp.expmOneParamSeriesFloat]
def step_coefficientsFloat (C G : Mat 𝕋 n n) (N : ℕ) : List (List (Mat 𝕋 n n)) :=
  (List.range N).foldl
    (fun acc k => acc ++ [(List.range (k + 2)).map (step_nextFloat (acc.getD k []) G C)])
    [[fun i j => addUp (if i = j then one else zero) zero]]

/-- The coefficients of `b^i` in `M(b)^(k-1) u(b)`, `k = 1` to `N`, from `T`, `u(b) = c + b g`;
the entry `0` is unused. -/
@[step_of MatExp.expmOneParamSeriesFloat]
def step_inputCoefficientsFloat (T : List (List (Mat 𝕋 n n))) (c g : Mat 𝕋 n 1) (N : ℕ) :
    List (List (Mat 𝕋 n 1)) :=
  [] :: (List.range N).map fun k => (List.range (k + 2)).map (step_nextFloat (T.getD k []) g c)

/-- The sums of `r^k/k! T[k]` over `k = 1` to `N` with the leading term of each `b^l`: the center
(the start, if any, then the first-order term and the others) and the generators `l = 1` to `N`,
the even ones halved with the half added to the center. -/
@[step_of MatExp.expmOneParamSeriesFloat]
def step_taylorTermsFloat {p : ℕ} (T : List (List (Mat 𝕋 n p))) (r : 𝕋) (fk : List 𝕋) (N : ℕ)
    (start : Option (Mat 𝕋 n p)) : Mat 𝕋 n p × List (Mat 𝕋 n p) :=
  -- the coefficients and the weights of the orders
  let zeroM : Mat 𝕋 n p := fun _ _ => zero
  let coeff (k l : ℕ) : Mat 𝕋 n p := (T.getD k []).getD l zeroM
  let weight (k : ℕ) : 𝕋 := fk.getD (k - 1) zero
  -- the center: the start, the first-order term and the centers of the other orders
  let first := step_scaleFloat (coeff 1 0) r
  let c₁ := match start with
    | some S => step_sumFloat S first
    | none => first
  let c₂ := (List.range (N - 1)).foldl
    (fun c k => step_sumFloat c (step_scaleFloat (coeff (k + 2) 0) (weight (k + 2)))) c₁
  (List.range N).foldl
    (fun (st : Mat 𝕋 n p × List (Mat 𝕋 n p)) l' =>
      let l := l' + 1
      let total := (List.range (N - l)).foldl
        (fun s k => step_sumFloat s (step_scaleFloat (coeff (k + l + 1) l) (weight (k + l + 1))))
        (step_scaleFloat (coeff l l) (weight l))
      let sum := if l % 2 = 0 then step_scaleFloat total (half one) else total
      ((if l % 2 = 0 then step_sumFloat st.1 sum else st.1), st.2 ++ [sum]))
    (c₂, [])

/-- A matrix zonotope from its center and generators, without an error box. -/
@[step_of MatExp.expmOneParamSeriesFloat]
def step_zonotopeFloat {p : ℕ} (c : Mat 𝕋 n p) (gens : List (Mat 𝕋 n p)) :
    Zonotope (Mat 𝕋 n p) where
  h := gens.length
  c := c
  G := fun j => gens.getD j (fun _ _ => zero)
  I_error := Interval.point fun _ _ => zero

end MatExp


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The enclosure, the remainder, the powers and the input terms of the series. -/
def MatExp.expmOneParamSeriesFloat (C G : Mat 𝕋 n n) (r : 𝕋) (N : ℕ) (rp fk : List 𝕋)
    (inp : Option (Mat 𝕋 n 1 × Mat 𝕋 n 1)) :
    Zonotope (Mat 𝕋 n n) × Option (Interval (Mat 𝕋 n n)) × List (Zonotope (Mat 𝕋 n n)) ×
      Option (Mat 𝕋 n 1 × List (Mat 𝕋 n 1)) :=
  let T := MatExp.step_coefficientsFloat C G N
  let enclosure := MatExp.step_taylorTermsFloat T r fk N
    (some fun i j => if i = j then one else zero)
  -- the powers (rM)^k, the first from the matrix zonotope scaled by `r`
  let Ar := MatExp.step_zonotopeFloat (MatExp.step_scaleFloat C r) [MatExp.step_scaleFloat G r]
  let powers := Ar :: (List.range (N - 1)).map fun k =>
    let Tk := T.getD (k + 2) []
    let rk := rp.getD (k + 1) zero
    MatExp.step_zonotopeFloat (MatExp.step_scaleFloat (Tk.getD 0 fun _ _ => zero) rk)
      ((Tk.drop 1).map fun M => MatExp.step_scaleFloat M rk)
  ( MatExp.step_zonotopeFloat enclosure.1 enclosure.2,
    MatExp.exponentialRemainder Ar.matInterval N, powers,
    inp.map fun ⟨c, g⟩ =>
      MatExp.step_taylorTermsFloat (MatExp.step_inputCoefficientsFloat T c g N) r fk N none )

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
