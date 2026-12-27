module

public import CORALean.NN.Definitions.Basic
public import CORALean.NN.Layers.Operations.SinghLineJacobian
public import CORALean.NN.Operations.SinghLineJacobianFloat
public import CORALean.NN.Theorems.Basic

@[expose] public section

/-!
# The brackets hold the derivatives of Singh's line of the sigmoid

`singhLineJacobianFloat` holds `singhLineJacobian` of the bounds, equal ends included.

## Inputs
* `k` – the exponential's precision
* `l` – the lower bound
* `u` – the upper bound

## Hypotheses
* none

## Conclusion
* every bracket holds its derivative
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float Float.FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- =======================================  MAIN THEOREM  ======================================= --

theorem singhLineJacobianFloat_outer (k : ℕ) (l u : 𝕋) : -- --- CONCL ---
    (singhLineJacobianFloat k l u).Holds
      (singhLineJacobian (toReal l) (toReal u)) := by -- --- PROOF ---
  classical
  have hL := Bracket.holds_point l
  have hU := Bracket.holds_point u
  have h1 := Bracket.holds_one (𝕋 := 𝕋)
  have h0 := Bracket.holds_zero (𝕋 := 𝕋)
  have hsl := hL.sigmoid k
  have hsu := hU.sigmoid k
  -- the derivatives and the slope
  have two : ∀ {K : Bracket 𝕋} {a : ℝ}, K.Holds a → (K + K).Holds (a * 2) := fun h => by
    rw [mul_two]; exact h.add h
  have hdl := hsl.mul (h1.sub hsl)
  have hdu := hsu.mul (h1.sub hsu)
  have hddl := hdl.mul (h1.sub (two hsl))
  have hddu := hdu.mul (h1.sub (two hsu))
  have hm := hdl.min hdu
  have hleft := hdl.isLe hdu
  have hml := hleft.pick (fun _ => hddl) fun _ => h0
  have hmu := hleft.pick (fun _ => h0) fun _ => hddu
  -- the values at the ends and their sign
  have hloL := (hdl.sub hm).sub (hL.mul hml)
  have hloU := (hL.mul hmu).neg
  have hhiL := (hU.mul hml).neg
  have hhiU := (hdu.sub hm).sub (hU.mul hmu)
  have hs := ((hsl.sub (hm.mul hL)).isLe (hsu.sub (hm.mul hU))).pick (fun _ => h1) fun _ => h1.neg
  exact ⟨hml, hmu, (hhiL.add hloL).half, (hhiU.add hloU).half, (hs.mul (hhiL.sub hloL)).half,
    (hs.mul (hhiU.sub hloU)).half⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
