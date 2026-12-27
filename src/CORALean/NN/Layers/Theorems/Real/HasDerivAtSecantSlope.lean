module

public import CORALean.NN.Layers.Definitions.SecantSlope
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The derivative of the secant's slope in the ends

For `l < u` the slope `m` of the secant has the derivative `(m - ϕ'(l)) / (u - l)` in `l` and
`(ϕ'(u) - m) / (u - l)` in `u`, here along any curve of the ends.

## Inputs
* `ϕ` – the function
* `ϕ'` – its derivative
* `a` – the lower end
* `b` – the upper end
* `a'` – the lower end's derivative
* `b'` – the upper end's derivative
* `t` – where the ends are differentiated

## Hypotheses
* `hϕ` – the function has the derivative
* `ha` – the lower end has its derivative
* `hb` – the upper end has its derivative
* `h` – the ends are in order

## Conclusion
* the slope has the derivative by the chain rule
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Real


-- =======================================  MAIN THEOREM  ======================================= --

theorem hasDerivAt_secantSlope {ϕ ϕ' : ℝ → ℝ} (hϕ : ∀ x, HasDerivAt ϕ (ϕ' x) x)
    {a b : ℝ → ℝ} {a' b' t : ℝ} (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t)
    (h : a t < b t) : -- --- CONCL ---
    HasDerivAt (fun s => secantSlope ϕ (a s) (b s))
      ((secantSlope ϕ (a t) (b t) - ϕ' (a t)) / (b t - a t) * a' +
        (ϕ' (b t) - secantSlope ϕ (a t) (b t)) / (b t - a t) * b') t := by -- --- PROOF ---
  have hne : b t - a t ≠ 0 := (sub_pos.mpr h).ne'
  have hn : HasDerivAt (fun s => ϕ (b s) - ϕ (a s)) (ϕ' (b t) * b' - ϕ' (a t) * a') t :=
    ((hϕ (b t)).comp t hb).sub ((hϕ (a t)).comp t ha)
  have hd : HasDerivAt (fun s => b s - a s) (b' - a') t := hb.sub ha
  have := hn.fun_div hd hne
  refine this.congr_deriv ?_
  simp only [secantSlope]
  field_simp
  ring

end CORALean.Real


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
