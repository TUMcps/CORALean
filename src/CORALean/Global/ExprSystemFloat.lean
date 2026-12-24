module

public import CORALean.Global.ExprFloat

@[expose] public section

/-!
# CORA.cpp's derivatives of a nonlinear system's dynamics, in its order

CORA.cpp's `NonlinearSys` differentiates its dynamics `f` (r components over the `d` variables
`z = (x, u)`) once, in its constructor: per component `i` and variable `j` the Jacobian entry
`∂f_i/∂z_j`, and right after it, for every `k ≥ j`, the Hessian entry `∂²f_i/∂z_j∂z_k`, stored at
`(i, j, k)` and `(i, k, j)`; entries never set are the constant 0. The third derivatives are taken
from the Hessian on first use: `∂/∂z_l` of the entry `(i, j, k)` for `j ≤ k ≤ l`, stored at the
six orders of `(j, k, l)`. A derivative that raises makes the whole step raise, in this order.
A `NonlinDASys` takes the Jacobian of `(f, g)` at once and the Hessian from it on first use.

## Inputs
* `f` – the components of the dynamics
* `d` – the number of variables

## Output
* the Jacobian (r d entries, row-major) and the Hessian (r d d), or the error CORA.cpp raises
-/

-- Authors:       Claude Opus 5.5
-- Written:       17-December-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `aux_derivatives` of `nonlinear_sys.cpp`: the Jacobian and the symmetric Hessian of `f`. -/
def ExprData.systemDerivativesFloat (f : Array (ExprData 𝕋)) (d : ℕ) :
    Except String (Array (ExprData 𝕋) × Array (ExprData 𝕋)) := do
  let r := f.size
  let mut jacobian : Array (ExprData 𝕋) := #[]
  let mut hessian : Array (ExprData 𝕋) := Array.replicate (r * d * d) (.const zero)
  for i in List.range r do
    for j in List.range d do
      -- the Jacobian entry, then its derivatives by the later variables
      let g ← (f.getD i (.const zero)).diffFloat j
      jacobian := jacobian.push g
      for k in List.range d do
        if j ≤ k then
          let h ← g.diffFloat k
          hessian := (hessian.set! ((i * d + j) * d + k) h).set! ((i * d + k) * d + j) h
  return (jacobian, hessian)

/-- `aux_third_derivatives` of `third_order_enclosure.cpp`: per component and `j ≤ k ≤ l` the
derivative of the Hessian entry `(i, j, k)` by `z_l`, at the six orders of `(j, k, l)`. -/
def ExprData.thirdDerivativesFloat (hessian : Array (ExprData 𝕋)) (r d : ℕ) :
    Except String (Array (ExprData 𝕋)) := do
  let idx := fun (i a b c : ℕ) => ((i * d + a) * d + b) * d + c
  let mut T : Array (ExprData 𝕋) := Array.replicate (r * d * d * d) (.const zero)
  for i in List.range r do
    for j in List.range d do
      for k in List.range d do
        for l in List.range d do
          if j ≤ k && k ≤ l then
            let t ← (hessian.getD ((i * d + j) * d + k) (.const zero)).diffFloat l
            -- the six orders share the expression
            for (a, b, c) in [(j, k, l), (j, l, k), (k, j, l), (k, l, j), (l, j, k), (l, k, j)] do
              T := T.set! (idx i a b c) t
  return T

/-- `aux_jacobian` of `nonlin_das_sys.cpp`: the Jacobian of the rows (f, then g) over the `d`
variables, row-major, all at once. -/
def ExprData.jacobianFloat (rows : Array (ExprData 𝕋)) (d : ℕ) :
    Except String (Array (ExprData 𝕋)) :=
  rows.foldlM (fun acc row => (List.range d).foldlM (fun acc j => do
    pure (acc.push (← row.diffFloat j))) acc) #[]

/-- `aux_second_derivatives` of the DAE's `hessian_enclosure.cpp`, on first use: per row and
`k ≥ j` the derivative of the Jacobian entry `(i, j)` by `z_k`, at `(i, j, k)` and `(i, k, j)`. -/
def ExprData.secondDerivativesFloat (jacobian : Array (ExprData 𝕋)) (rows d : ℕ) :
    Except String (Array (ExprData 𝕋)) := do
  let mut H : Array (ExprData 𝕋) := Array.replicate (rows * d * d) (.const zero)
  for i in List.range rows do
    for j in List.range d do
      for k in List.range d do
        if j ≤ k then
          let h ← (jacobian.getD (i * d + j) (.const zero)).diffFloat k
          H := (H.set! ((i * d + j) * d + k) h).set! ((i * d + k) * d + j) h
  return H

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
